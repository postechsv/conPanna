# Certificate normalization: working notes

Goal: every unification problem of the fragment gets a certificate the Lean checker accepts.
Maude's footprint stays the certificate's backbone; an untrusted normalizer turns it into steps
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

## Progress

- `abstract` is in the checker (`Check.lean`, rule `abstract i x t l r p`; completeness case
  in `Completeness.lean`: the valuation extended by `x := ⟦t⟧`), read by `certify_comp`.
- The producer computes an ACU step itself where Maude's subproblem does not map, as the
  checker computes it (same unknowns, basis, selections, θ, pending), abstracting first an
  alien that holds an unknown of its own equation; below such a step the derivation is ours.
- `producer/tests/udf/Abstract.lean`: `X + cell(X) ≟ Y + cell(Z)` certified (standard axioms).
- Fuzzer, seed 11, 400 problems: 361 certified by the producer (was 309); producer
  regression 259/259; Lean examples and udf tests unchanged.

## Next gap: equations that fail by size (cycles)

`W + a ≟ box(k(W))` has no solution: count the constructors, the left side has `|W| + 1`,
the right side `|W| + 2`. Neither Maude's footprint (no branch) nor the calculus closes it:
abstracting and solving reproduces the equation, so our derivation does not terminate (38
of the 39 remaining fuzz failures). The `occurs` step (`X = cell(X)`) is the special case,
and Lean already rejects it today (the tactic maps it to `clash`, which needs two
constructor terms).

Proposed rule `size i`: refute equation `i` when its size balance is infeasible. With
`|c(t₁ … tₙ)| = 1 + Σ|tᵢ|`, `|t + u| = |t| + |u|`, `|e| = 0`, an equation gives
`k + Σ aₓ|x| = 0` (left minus right); it has no solution with all `|x| ≥ 0` when `k > 0` and
every `aₓ ≥ 0`, or `k < 0` and every `aₓ ≤ 0`. Soundness needs a size on the model's values
with these laws: a new field of the model and of `Model.Lawful`; `#quotient_model` generates
it for quotient sorts (it respects the ACU laws), `sizeOf` serves the free inductive sorts.

## Progress (normalizer)

- Coupled ACU systems, a bag variable bounded by Maude, and selections that differ from the
  calculus's go to our own step (no assertion failures).
- No GROUND step any more: ground equations are decomposed, clashed or ACU-solved (the
  checker's GROUND refutes only two free terms; `b = c + a + c + a` was rejected).
- A problem without variables gets Maude's one answer, the empty substitution.
- An ACU step is abstracted only if it has selections; with none, it refutes the equation as
  it stands (`W + a = box(k(W))` closes, where abstracting looped).
- `tools/fuzz_lean.py` writes fuzz problems the producer certifies, with Maude's answers, as
  a Lean file: 130 problems (`tests/fuzzlean/`), all certified (complete and sound).
- Fuzzer, seeds 11 and 3 (800 problems): 669 certified; all 131 failures need the size rule
  (97 occurs steps, 34 size-infeasible equations the derivation cannot close).

## Size (done)

- Model interface (`Core.lean`): `size` per value (`sizeOf`), a weight per constructor (1;
  `Nat`'s zero 0), laws `size_build` (a constructor adds its weight to its arguments' sizes)
  and `size_acu` (an ACU operator adds, its identity is 0). `#quotient_model` gives each
  quotient sort a `SizeOf` (defined on the free type, kept by the relation) and a lemma per
  constructor; `Model.lean` proves the laws (mostly by `rfl`).
- Size lemma (`Size.lean`, `eval_size`): a term's value has size `wsum t + Σ` its variables'
  sizes (one per occurrence). CLASH also fires when `sizeClash l r` (`Check.lean`); proof
  `sizeClash_sound`. The occurs check is the case `x = t[x]`.
- Producer: a size clash on any equation of a state is emitted first.
- Results: fuzzer 791 of 800 certified (was 669); Lean samples 210/210 (`tests/fuzzlean/`),
  `tests/udf/Size.lean` (occurs through a free constructor, through a bag's atom, unbalanced
  sizes); examples and udf tests unchanged, standard axioms.
- Left: 9 of 800 loop in our own derivation. Their impossibility needs several equations at
  once (after abstraction, each equation's sizes can balance); Maude avoids them by its own
  cycle detection over its bindings.

## Loops (fixed, no new rule)

The producer no longer names the whole alien (`cell(X)` by `V`): `V`, a bag variable, could
take any number of atoms, so the next ACU step split it without end. It names the unknown's
occurrence inside the alien instead, with the same ABSTRACT rule (`t := X`):

    X + cell(X) = Y + cell(Z)    becomes    X + cell(X') = Y + cell(Z),   X' = X

`cell(X')` stays one atom (bound 1, as Maude's alien), independent of the equation's
unknowns, so the ACU step is the calculus's ordinary one; the selection's binding of `X` then
reaches `X'` through `X' = X` (ELIM, or CLASH by size if it is cyclic).

Results: fuzzer 1200 of 1200 (seeds 11, 3, 29); producer regression 259/259; the former
loops (`tests/cyclic/`) and 363 fuzz problems certified in Lean (`tests/fuzzlean/`).

## Abstract replaced by FSCD-style alien equations (2026-12-04)

ACU-Solve now gives every selected vector its fresh variable `Z_k` (not only the alien-free
ones) and adds `alien = Z_k` for each alien, with θ applied to these equations too, as in
FSCD 2022. So the binding of `X` reaches the `X` inside `cell(X)`, and the ABSTRACT rule is
gone (checker, proof, tactic, producer). The producer eliminates `Z_k := alien` next, which
gives back Maude's state wherever the aliens hold no variable of their own system.


## Purify split from ACU-Solve (2026-12-04)

A separate, theory-independent PURIFY rule replaces chosen atoms of an equation by fresh bag
variables `V` and appends the naming equations `atom = V` to the state. ACU-Solve then
accepts only variables as unknowns: a variable has bound 1 iff the state names it by an
atom, and two such variables clash iff their atoms do. Its premise is `⟨αθ_S, Eθ_S⟩`, so
the naming equations become `atom θ = Z_k` by θ alone; ACU-Solve has no pending equations.
The producer emits one purify step before each ACU step with atom unknowns, and falls back
to its own ACU step when one atom labels several of Maude's unknowns.

Results: udf tests 9/9; fuzzer 1200 of 1200 (seeds 11, 3, 29); Lean samples Loops,
Wide60_0, Wide60_3.
