import conPanna.Certification.Tactic.Certify
open Unification
namespace UdfTest.NoAtoms
namespace Free
inductive B where
  | e
  | u (x y : B)
end Free
attribute [assoc, comm, id Free.B.e] Free.B.u
#quotient_model
open B
/-- `X ∪ Y ≟ Z ∪ e`: `Z` is the union. -/
def problem : Problem B (B × B × B) := .bind fun (X, Y, Z) => (u X Y, u Z e)
def answers : UnifierSet (B × B × B) := [.bind fun ((X, Y) : B × B) => (X, Y, u X Y)]
theorem complete : Unification.complete problem answers := by certify_comp
theorem sound : Unification.sound problem answers := by certify_sound
end UdfTest.NoAtoms
