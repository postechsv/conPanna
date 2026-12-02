import examples.Cham.rule
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import conPanna.Core.Narrowing
import conPanna.Core.Tactic.Unify
import conPanna.Obligation.Tactic.Obligations
import conPanna.Obligation.Tactic.Defer
import conPanna.Core.Subsumption
import conPanna.Core.Tactic.Match
import conPanna.Core.Tactic.Narrow

/-!
The machine keeps a cell, and keeps the number of tokens outside cells or directly inside
a top-level cell (the only places the rules move tokens): the invariant states both, for
three such tokens.
-/

namespace Cham

open Expresso Unification Narrowing Subsumption Solution

/-- The tokens at the top of a solution. -/
def top (S : Solution) : Nat := (S.toMultiset.map fun | .tok => 1 | .cell _ => 0).sum

/-- The tokens at the top, or directly inside a top-level cell. -/
def tokens (S : Solution) : Nat := (S.toMultiset.map fun | .tok => 1 | .cell T => top T).sum

@[simp] theorem top_empty : top empty = 0 := by simp [top]
@[simp] theorem top_tok : top tok = 1 := by simp [top]
@[simp] theorem top_cell (S : Solution) : top (cell S) = 0 := by simp [top]
@[simp] theorem top_union (S T : Solution) : top (union S T) = top S + top T := by simp [top]

@[simp] theorem tokens_empty : tokens empty = 0 := by simp [tokens]
@[simp] theorem tokens_tok : tokens tok = 1 := by simp [tokens]
@[simp] theorem tokens_cell (S : Solution) : tokens (cell S) = top S := by simp [tokens]
@[simp] theorem tokens_union (S T : Solution) : tokens (union S T) = tokens S + tokens T := by
  simp [tokens]

/-- `cell(S), R` with three tokens: a cell, and the tokens. -/
def cellP : Patch Solution := .bind fun ((S, R) : Solution × Solution) =>
  ⟨union (cell S) R, tokens (union (cell S) R) = 3⟩

def invP : Pattern Solution := [cellP]

/-- `cham(invP) ⊆ invP`: both rules keep a cell and the tokens. -/
theorem cham_preserves_inv : isOverPost cham invP invP := by
  narrow cham from invP
    using [Solution.union_empty, Solution.empty_union]
    as post hpost
  refine over_of_subsumes hpost.1 (subsumes_of_cover fun a ha => ?_)
  rw [← post_eq] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  -- enter (1–2: the cell entered is the pattern's, or another), exit (3–4: likewise)
  rcases ha with rfl | rfl | rfl | rfl <;>
    (apply subsumes_one; maude_match cellP; simp at hc ⊢; omega)

end Cham
