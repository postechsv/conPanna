import conPanna.Core.Narrowing
import Lean

/-! ## Dropping empty patches
A patch whose condition is `False` holds for no state. `drop_empty at h` removes such
patches from the post of `h : isPost R S P`: the shorter list is a different term but
holds for the same states, so `isPost` carries over (`isPost_of_holds_iff`). -/

-- should appear near isPost at core.lean
-- used by drop_empty tactic
open Lean Meta Elab Tactic in
/-- Remove the patches with condition `False` from the post of `h : isPost R S P`. -/
elab "drop_empty" " at " h:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← getLocalDeclFromUserName h.getId).type
  unless ty.isAppOfArity ``Expresso.isPost 4 do
    throwError "drop_empty: {h} is not `isPost R S P`"
  let some (T, ps) := ty.appArg!.listLit? | throwError "drop_empty: the post is not a list"
  -- `Patch.bind fun x => { state := …, cond := False }`
  let empty (p : Expr) : Bool := p.isAppOfArity ``Expresso.Patch.bind 3 &&
    match p.appArg! with
    | .lam _ _ b _ => b.isAppOfArity ``Expresso.PatchBody.mk 3 && b.appArg!.isConstOf ``False
    | _ => false
  let keep := ps.filter (!empty ·)
  if keep.length == ps.length then return
  let Q ← Term.exprToSyntax (← mkListLit T keep)
  evalTactic (← `(tactic| replace $h:ident := Expresso.isPost_of_holds_iff $h:ident (Q := $Q)
    (fun _ => by simp only [Expresso.Pattern.holds_cons, Expresso.Pattern.holds_nil,
      Expresso.Patch.holds, Expresso.PatchBody.holds, and_false, exists_false, false_or])))
