import conPanna.Certification.Tactic.Certify

/-! Ground unifiers (no variables, `fun (_ : Unit) => …`): `X ∪ {a} ≟ {a} ∪ {a}` has the
single solution `X = {a}`; `X ∪ Y ≟ e` on a sort without atoms has `X = Y = e`. -/

open Unification

namespace UdfTest.Ground

inductive Elem where
  | a

namespace Free
inductive Bag where
  | empty
  | single (e : Elem)
  | union (X Y : Bag)
inductive B where
  | e
  | u (x y : B)
end Free

attribute [assoc, comm, id Free.Bag.empty] Free.Bag.union
attribute [assoc, comm, id Free.B.e] Free.B.u
#quotient_model

open Bag B

def problem : Problem Bag Bag :=
  .bind fun (X : Bag) => (union X (single .a), union (single .a) (single .a))

def answers : UnifierSet Bag := [.bind fun (_ : Unit) => single .a]

theorem complete : Unification.complete problem answers := by
  certify_comp

theorem sound : Unification.sound problem answers := by
  certify_sound

def problem₂ : Problem B (B × B) := .bind fun (X, Y) => (u X Y, e)

def answers₂ : UnifierSet (B × B) := [.bind fun (_ : Unit) => (e, e)]

theorem complete₂ : Unification.complete problem₂ answers₂ := by
  certify_comp

theorem sound₂ : Unification.sound problem₂ answers₂ := by
  certify_sound

end UdfTest.Ground
