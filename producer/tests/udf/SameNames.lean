import conPanna.Certification.Tactic.Certify
open Unification
namespace UdfTest.SameNames
inductive Elem where
  | a | b
namespace Ctor
inductive A where
  | empty
  | single (e : Elem)
  | union (x y : A)
inductive B where
  | empty
  | single (e : Elem)
  | union (x y : B)
end Ctor
attribute [assoc, comm, id Ctor.A.empty] Ctor.A.union
attribute [assoc, comm, id Ctor.B.empty] Ctor.B.union
#quotient_model
structure Conf where
  p : A
  q : B
/-- `⟨X ∪ {a}, Y ∪ {b}⟩ ≟ ⟨{a} ∪ U, {b} ∪ V⟩`. -/
def problem : Problem Conf (A × B × A × B) :=
  .bind fun (X, Y, U, V) =>
    (⟨A.union X (A.single .a), B.union Y (B.single .b)⟩,
     ⟨A.union (A.single .a) U, B.union (B.single .b) V⟩)
def answers : UnifierSet (A × B × A × B) := [.bind fun ((Z, W) : A × B) => (Z, W, Z, W)]
theorem complete : Unification.complete problem answers := by certify_comp
theorem sound : Unification.sound problem answers := by certify_sound
end UdfTest.SameNames
