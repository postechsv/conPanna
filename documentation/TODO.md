# TODO

## Next: a cheaper kernel check of an ACU basis (2026-12-02)

**Goal.** Make the kernel's check of an ACU step scale with the size of the solution basis,
not with the size of the search box, without trusting anything new.

**Why.** For each ACU step the checker recomputes the basis (the minimal admissible solutions
of the step's equation) by enumerating every vector whose entries sum to at most 2M, where M
is the largest multiplicity. That is (n + 2M choose n) vectors for n unknowns. It is the main
cost of large certificates: one step with 9 unknowns took 18 s and several GB in the kernel.

**Idea.** Search like Contejean–Devie, and let the certificate's basis prune the search:

1. *Balanced paths.* Build vectors one unit at a time, keeping the running balance (left side
   minus right side) between −M and M: add to a positive-coefficient position while the
   balance is ≤ 0, else to a negative one. Every minimal solution is reached this way.
2. *Pruning by the supplied basis.* Cut a branch as soon as its vector is ≥ some vector of the
   certificate's basis: any extension is larger, so it cannot be a new minimal solution.

The kernel then checks: (a) each supplied vector is an admissible minimal solution, and (b) the
pruned search finds no admissible solution outside the supplied basis.

**Measured** (Python prototype; vectors visited, worst of 5 random equations per row):

| unknowns | M | today (box) | balanced paths | + pruning | basis size |
|---|---|---|---|---|---|
| 6 | 3 | 924 | 126 | 28 | 12 |
| 9 | 4 | 24,310 | 3,109 | 120 | 53 |
| 10 | 6 | 646,646 | 46,378 | 97 | 32 |
| 12 | 4 | 125,970 | 11,835 | 329 | 141 |
| 12 | 6 | 2,704,156 | 297,089 | 450 | 126 |

On the 108 ACU steps of fuzz certificates (all small), the balanced search found exactly the
checker's basis every time and visited 8–16% of the box. With pruning, the work is about 2–4×
the basis size.

**Correctness argument.**
- Reachability: every minimal solution lies on a balanced path. This is the argument of
  `Reflect/MinimalBound.lean` (the balance stays in (−M, M]).
- Pruning is safe: if a prefix `p` of a minimal solution `m` satisfied `p ≥ b` for a supplied
  `b`, then `b ≤ m`, so `b = m` by minimality, and `m` is supplied already.

**Tasks.**
- [ ] Write the pruned balanced-path search as a checker function (`Check.lean`).
- [ ] Prove its completeness: reachability (reuse `MinimalBound.lean`) and the pruning lemma.
- [ ] Use it in the ACU rule's check instead of the box enumeration; the rule itself does not
      change.
- [ ] Pass the certificate's basis from `certify_comp` (certificates already carry it).
- [ ] Measure kernel time and memory on `tests/fuzzlean/` and on large synthetic steps.

## Next: version the certificate cache

`narrow` stores each certificate in `producer/.cache/udf/<key>.udf`, where the key is a hash of
the claim only (`UdfStore.claim`). After a change to the calculus or to the certificate format,
`certify_comp` still loads the old certificates, and the kernel rejects them (seen after the
FSCD-style ACU-Solve change: 4 Bakery obligations failed until the cache was moved aside).

- [ ] Put a format version (or a hash of the checker's rules) into the key, so a change of the
      calculus invalidates the cache.

## Later: two ACU operators on one sort

**The case.** One sort with two ACU operators, freely mixed:

```
fmod MIX is
  sort S .
  ops a b : -> S [ctor] .
  op 0 : -> S [ctor] .
  op nil : -> S [ctor] .
  op _+_ : S S -> S [ctor assoc comm id: 0] .
  op _|_ : S S -> S [ctor assoc comm id: nil] .
endfm
```

`X + Y =? a | b` has the solutions `X = a | b, Y = 0` and `X = 0, Y = a | b`: a `+`-sum equals
a `|`-term only by collapse (one summand is `+`'s identity).

**Why we cannot handle it.** `#quotient_model` rejects a sort with two operators with laws,
and splitting the sort does not help: after the split, the injected `a | b` is a one-element
`+`-bag, distinct from `a | b`, so `(a | b) + 0 = a | b` and the solutions above are lost.

**Stratified specifications are fine.** When one operator's terms reach the other only under
a free constructor (CCS: sums only under `choice`), giving each operator its own sort is
exact; that is what `examples/CCS` does.

**What it would take.** The combination method in the checker's calculus: purification (as
ACU-Solve's alien equations `alien = Z`), guessing which theory owns each variable and which variables are identified, and
collapse branches; a model interface where a sort is no longer one multiset view.

**The core difficulty: collapsing aliens.** An *alien* is a subterm headed by the other
operator, inside a sum: in `X + (Z | W)`, the alien of the `+`-equation is `Z | W`. Solving a
`+`-equation counts each alien as one element of the `+`-multiset. An alien without
variables (`a | b`) always is one element. An alien with variables may *collapse*: if
`W = nil`, then `Z | nil = Z`, and `Z` may be a `+`-sum of several elements. Example:

```
X + (Z | W)  =?  a + b + c
```

Counting `Z | W` as one element finds the solutions where it equals one of `a`, `b`, `c`,
but misses `W = nil, Z = b + c, X = a`. A correct step must branch: the alien collapses
(`W = nil`, then solve again), or it does not; and the second branch must remember
`W ≠ nil`, a constraint the calculus cannot express today. (Maude marks such aliens in its
ACU solver.) A cheap first step: allow two operators on one sort only with aliens without
variables, which cannot collapse.

- [ ] Detect stratified specifications and split them automatically, or explain the split in
      `Signature/README.md`.
- [ ] Design the combination steps and their correctness (completeness of the branches).
