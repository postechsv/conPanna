import examples.PetriNet.Ticket.rule
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import conPanna.Narrowing.Narrowing
import conPanna.Unification.Tactics.maudeUnify
import conPanna.Later
import conPanna.Subsumption
import conPanna.Unification.Tactics.maudeMatch
import conPanna.narrow

/-!
The ticket machine: the money in the marking is conserved. Every transition exchanges
tokens of equal value (dollar 100, quarter 25, t1 50, t2 75, in cents). The invariant is
stated for the paper's starting marking, four quarters and two dollars: 300 cents.
-/

namespace Ticket

open Expresso Unification Narrowing Subsumption Marking

/-- The value of a token, in cents. -/
def price : Marking.Atom → Nat
  | .dollar => 100
  | .quarter => 25
  | .t1 => 50
  | .t2 => 75

/-- The value of a marking: its tokens' prices, added up. -/
def value (M : Marking) : Nat := (M.toMultiset.map price).sum

@[simp] theorem value_union (X Y : Marking) : value (union X Y) = value X + value Y := by
  simp [value]

@[simp] theorem value_dollar : value dollar = 100 := by simp [value, price]
@[simp] theorem value_quarter : value quarter = 25 := by simp [value, price]
@[simp] theorem value_t1 : value t1 = 50 := by simp [value, price]
@[simp] theorem value_t2 : value t2 = 75 := by simp [value, price]

/-- The markings worth 300 cents, the value of the paper's starting marking. -/
def worthP : Patch Marking := .bind fun (M : Marking) => ⟨M, value M = 300⟩

def invP : Pattern Marking := [worthP]

/-- `net(invP) ⊆ invP`: every transition keeps the value. -/
theorem net_preserves_inv : isOverPost net invP invP := by
  narrow net from invP
    using [Marking.union_unit, Marking.unit_union]
    as post hpost
  refine over_of_subsumes hpost.1 (subsumes_of_cover fun a ha => ?_)
  rw [← post_eq] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  -- one case per transition: the tokens taken and given are worth the same
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    (apply subsumes_one; maude_match worthP
     simp at hc ⊢; omega)

end Ticket
