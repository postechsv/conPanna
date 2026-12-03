import conPanna.Certification.Tactic.Certify

/-! A cycle through an ACU operator: a tree holds a forest, a forest is a bag of trees. -/

open Unification

namespace UdfTest.Cyclic

namespace Ctor
mutual
inductive Tree where
  | leaf
  | node (f : Forest)
inductive Forest where
  | empty
  | single (t : Tree)
  | union (f g : Forest)
end
end Ctor

attribute [assoc, comm, id Ctor.Forest.empty] Ctor.Forest.union
#quotient_model

open Tree Forest

/-- `node(single(X) ∪ F) ≟ node(single(leaf) ∪ G)`. -/
def problem : Problem Tree (Tree × Forest × Forest) :=
  .bind fun (X, F, G) => (node (union (single X) F), node (union (single leaf) G))

/-- The two subtrees are different atoms, or the same one (`X := leaf`). -/
def answers : UnifierSet (Tree × Forest × Forest) :=
  [ .bind fun ((X, Z) : Tree × Forest) => (X, union (single leaf) Z, union (single X) Z),
    .bind fun (Z : Forest) => (leaf, Z, Z) ]

theorem complete : Unification.complete problem answers := by
  certify_comp

theorem sound : Unification.sound problem answers := by
  certify_sound

end UdfTest.Cyclic
