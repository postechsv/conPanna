import conPanna.Certification.Tactic.Certify

/-! Equations refuted by size (CLASH, sizes that cannot balance): an occurs check through a
free constructor, one through an atom of a bag, and `X + tok ≟ cell(cell(X))`. -/

open Unification

namespace UdfTest.Size

inductive Tree where
  | leaf
  | node (l r : Tree)

namespace Free
inductive Sol where
  | empty
  | tok
  | cell (S : Sol)
  | union (S T : Sol)
end Free

attribute [assoc, comm, id Free.Sol.empty] Free.Sol.union
#quotient_model

open Sol

/-- `X ≟ node(X, Y)`: the occurs check. -/
def occursFree : Problem Tree (Tree × Tree) := .bind fun (X, Y) => (X, Tree.node X Y)

theorem occursFree_complete : Unification.complete occursFree ([] : UnifierSet.{0, 0} _) := by
  certify_comp

/-- `X ≟ cell(X) + Y`: an occurs check through a bag's atom. -/
def occursBag : Problem Sol (Sol × Sol) := .bind fun (X, Y) => (X, union (cell X) Y)

theorem occursBag_complete : Unification.complete occursBag ([] : UnifierSet.{0, 0} _) := by
  certify_comp

/-- `X + tok ≟ cell(cell(X))`: sizes `|X| + 1` and `|X| + 2`. -/
def unbalanced : Problem Sol Sol := .bind fun (X : Sol) => (union X tok, cell (cell X))

theorem unbalanced_complete : Unification.complete unbalanced ([] : UnifierSet.{0, 0} _) := by
  certify_comp

#print axioms occursBag_complete

end UdfTest.Size
