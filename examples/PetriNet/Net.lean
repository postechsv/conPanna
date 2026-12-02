import conPanna.Core.Rewriting
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
Place/transition Petri nets, generically (Meseguer, "Conditional rewriting logic as a
unified model of concurrency", §5.3.1): a Petri net is a rewrite theory.

* `MarkingSort M union empty`: the markings `M` form a commutative monoid (`union`, `empty`)
  whose atoms are the places; `tokens` reads a marking as the multiset of its places. A net
  declares its marking sort Maude-style, with the places as constants and `union` ACU with
  identity `empty`; `#quotient_model` generates it, and the instance is one line. `union`
  and `empty` are the net's own constructors, found by instance resolution, so the net's
  rules are built from constructors.
* `transition pre post`: the rewrite rule `pre ⊗ R ⇒ post ⊗ R` consuming the tokens `pre`
  and producing `post`, where `R` is the rest of the marking.
* A net is the system of its transitions; its invariants are proved by narrowing it, like
  any other system.
* `weight w`: the weight of a marking, given a weight `w` per place (P-invariants).
-/

namespace PetriNet

open Expresso

/-- The markings `M` of a net: a commutative monoid (`union`, `empty`) whose atoms are the
places. -/
class MarkingSort (M : Type) (union : outParam (M → M → M)) (empty : outParam M) where
  /-- The places. -/
  Place : Type
  /-- A marking as the multiset of its places. -/
  tokens : M → Multiset Place
  tokens_union : ∀ a b, tokens (union a b) = tokens a + tokens b
  tokens_empty : tokens empty = 0

open MarkingSort

/-- The transition consuming `pre` and producing `post`: `pre ⊗ R ⇒ post ⊗ R`. -/
abbrev transition {M : Type} {union : M → M → M} {empty : M} [MarkingSort M union empty]
    (pre post : M) : Rule M :=
  .bind fun (R : M) => { lhs := union pre R, rhs := union post R }

variable {M : Type} {union : M → M → M} {empty : M} [MarkingSort M union empty]

/-- The weight of a marking: the weights `w` of its places, added up. -/
def weight (w : Place M → Nat) (m : M) : Nat := ((tokens m).map w).sum

@[simp] theorem weight_union (w : Place M → Nat) (a b : M) :
    weight w (union a b) = weight w a + weight w b := by
  simp [weight, tokens_union]

@[simp] theorem weight_empty (w : Place M → Nat) : weight w (empty : M) = 0 := by
  simp [weight, tokens_empty]

end PetriNet
