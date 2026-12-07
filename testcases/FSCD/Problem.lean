import conPanna.Certification.Tactic.Certify

/-! # FSCD: the running example of FSCD 2022 (LIPIcs.FSCD.2022.8)

    X ∪ X ∪ Y ∪ {a} ∪ {b} ∪ {c}  ≟  {b} ∪ {b} ∪ {b} ∪ {c} ∪ Z

A minimal model (multisets of `a`, `b`, `c` with an associative, commutative union whose
unit is `empty`), the problem, Maude's two unifiers, and the two certified claims. See
README.md for the steps that produce and check them. -/

open Unification

namespace Testcases.FSCD

inductive Elem where
  | a | b | c

namespace Ctor
inductive Bag where
  | empty
  | single (e : Elem)
  | union (X Y : Bag)
attribute [assoc, comm, id Bag.empty] Bag.union
end Ctor

-- The model: `Bag` becomes the quotient of the free terms by the laws above. Also
-- writes the model as a Maude module (`producer/.cache/ctor-<hash>.maude`).
#quotient_model Ctor

open Elem Bag

/-- The problem, over the variables `(X, Y, Z)`. -/
def problem : Problem Bag (Bag × Bag × Bag) :=
  .bind fun (X, Y, Z) =>
    (union (union (union (union (union X X) Y) (single a)) (single b)) (single c),
     union (union (union (union (single b) (single b)) (single b)) (single c)) Z)

/-- Maude's two unifiers: the extra `b` on the right comes from `X` (once, as `X` is
doubled) or from `Y` (twice). `U`, `V` are their own fresh variables. -/
def answers : UnifierSet (Bag × Bag × Bag) :=
  [ .bind fun ((U, V) : Bag × Bag) =>
      (union (single b) U, V, union (union (union (single a) U) U) V),
    .bind fun ((U, V) : Bag × Bag) =>
      (U, union (union (single b) (single b)) V, union (union (union (single a) U) U) V) ]

/-- Completeness: every unifier of `problem` is an instance of one of `answers`. The
tactic obtains a certificate from the instrumented Maude, and the kernel checks it. -/
theorem complete : Unification.complete problem answers := by
  certify_comp

/-- Soundness: each answer unifies `problem`. -/
theorem sound : Unification.sound problem answers := by
  certify_sound

end Testcases.FSCD

-- only the standard axioms (propext, Classical.choice, Quot.sound)
#print axioms Testcases.FSCD.complete
#print axioms Testcases.FSCD.sound
