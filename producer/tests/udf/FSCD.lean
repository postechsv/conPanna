import conPanna.Certification.Tactic.Certify

/-! The running example of FSCD 2022 (LIPIcs.FSCD.2022.8): `X X Y a b c ≟ b b b c Z`, with
repeated arguments (`X` twice on the left, `b` three times on the right). -/

open Unification

namespace UdfTest.FSCD

inductive Elem where
  | a | b | c

namespace Ctor
inductive Bag where
  | empty
  | single (e : Elem)
  | union (X Y : Bag)
end Ctor

attribute [assoc, comm, id Ctor.Bag.empty] Ctor.Bag.union
#quotient_model

open Elem Bag

def problem : Problem Bag (Bag × Bag × Bag) :=
  .bind fun (X, Y, Z) =>
    (union (union (union (union (union X X) Y) (single a)) (single b)) (single c),
     union (union (union (union (single b) (single b)) (single b)) (single c)) Z)

/-- Maude's two unifiers: the extra `b` on the right comes from `X` (once, as `X` is
doubled) or from `Y` (twice). -/
def answers : UnifierSet (Bag × Bag × Bag) :=
  [ .bind fun ((U, V) : Bag × Bag) =>
      (union (single b) U, V, union (union (union (single a) U) U) V),
    .bind fun ((U, V) : Bag × Bag) =>
      (U, union (union (single b) (single b)) V, union (union (union (single a) U) U) V) ]

theorem complete : Unification.complete problem answers := by
  certify_comp

theorem sound : Unification.sound problem answers := by
  certify_sound

end UdfTest.FSCD
