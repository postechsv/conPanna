# Certificate normalization: working notes

Goal: every unification problem of the fragment gets a certificate the Lean checker accepts.
Maude's trace stays the certificate's backbone; an untrusted normalizer turns it into steps
of the checker's calculus; the checker gains only general, proved rules.

## Phase 0: what fails (fuzzer)

`producer/tools/fuzz.py` generates random systems over the many-sorted models of
`producer/tests/fuzz/models.maude` (flat bags; a self-cyclic bag, CHAM; a bag cycling through
a free sort, BOXED; two ACU sorts in one cycle, TWO; atoms with free-sort arguments, NUMS)
and runs each through the producer. Failing problems are saved in `producer/tests/fuzzfail/`.

Seed 11, 400 problems: 309 certified, 91 failed.

| Failure (producer) | Problems | Models |
|---|---|---|
| an alien contains a bag variable of its own system (`X + cell(X) = …`) | 86 | CHAM, BOXED |
| Maude's system is weaker than the calculus's | 3 | FLAT, TWO |
| cannot reduce Maude's system to the calculus's | 1 | BOXED |
| leaves not all covered, on `a = a` | 1 | BOXED |

The other give-up points of the producer did not fire.

## The cyclic case (`X + cell(X) = …`)

The checker's ACU rule accepts an alien holding a bag variable of its own equation (an
argument only has to be constructor-headed or a bag variable), and is proved correct as is.
But the derivation cannot be finished: the rule substitutes the selection's bindings θ into
the solved part and the other equations, not into the pending alien equations (as Maude's
lazy bindings). So `X` keeps occurring inside `cell(X)` in the solved part while `X` itself
is bound, and no later rule reconnects them; the leaves are not unifiers and `cover` fails.
(Tried: dropping the producer's restriction certifies nothing; the leaves are 0 of 2
unifiers on `X + cell(X) = Y + cell(Z)`.)

Fix: **abstraction**. Before solving, name each alien holding a bag variable of its own
equation by a fresh variable:

    X + cell(X) = Y + cell(Z)    becomes    X + V = Y + cell(Z),   V = cell(X)

Now the ACU equation has no such alien; its solution binds `V` like any bag variable, and
`V = cell(X)` is an ordinary equation of the state, which receives θ.

Rule `abstract i t x`: in equation `i`, replace the subterm `t` by the fresh variable `x` (of
`t`'s sort), and add the equation `x = t`. Completeness: a solution ρ of the state extends to
ρ[x := ⟦t⟧ρ], a solution of the new state, as `x` is fresh. Lemma needed: evaluating a term
with `t` replaced by `x` under ρ[x := ⟦t⟧ρ] gives its value under ρ.

## Open: following Maude after a step of our own

After an abstraction, our ACU equation differs from Maude's (`V` is a bag variable; Maude has
the alien `cell(X)`, bounded by 1), so Maude's basis and branches no longer apply. The step
must be computed by the normalizer (the checker's own algorithm, `Dio.basis`). Below it,
two ways:

1. compute the rest of the subtree too (no Maude); then totality needs a termination
   argument for our own strategy, on cycles;
2. rejoin Maude's tree: each of our branches is an instance of one of Maude's (both are
   complete), shown by rule `instance` with a witness substitution. Finding the witness
   means matching our state against Maude's branch states modulo ACU.

This choice decides the shape of the normalizer and must be settled before code.
