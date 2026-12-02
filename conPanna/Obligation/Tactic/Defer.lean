import Lean
import conPanna.Certification.Tactic.Support.UdfStore

/-!
Deferred obligations: prove a theorem top-down now, its obligations elsewhere later.

* `later` closes a goal like `sorry`, but first makes its statement self-contained:
  the proof's local `let`s are unfolded, so the hole states a closed obligation.
* `#obligations thm` prints `thm`'s holes as theorem statements
  `thm.obligation_k`, ready to be pasted into another file and proved.
* `#link thm` rebuilds `thm`'s proof as `thm.linked`, with each such hole replaced by
  the theorem proving it; holes without one stay open (with a warning). The kernel
  re-checks the result.

The holes are ordinary `sorry`s (Lean's warning applies); `#print axioms` shows
whether a theorem still depends on any. `narrow` leaves its certification claims as the
typed axioms `laterAx` (completeness) and `laterSoundAx` (soundness), which are holes in the
same sense; `#claims thm` lists those `thm` still depends on.
-/

namespace Later

open Lean Meta Elab Tactic Command

/-- Close the goal like `sorry`, with its statement made self-contained. -/
elab "later" : tactic => withMainContext do
  let goal ← getMainGoal
  let P ← zetaReduce (← instantiateMVars (← goal.getType))
  if P.hasFVar then
    throwError "later: the statement depends on local variables{indentExpr P}"
  goal.assign (← mkSorry P false)
  replaceMainGoal []

end Later

namespace UdfStore

open Lean Meta Elab Tactic Unification MaudeAdapter

/-- Close a certificate goal of narrowing: `complete P U` by `laterAx key P U`,
`sound P U` by `laterSoundAx P U`, anything else like `later`. -/
elab "later_claim" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← zetaReduce (← instantiateMVars (← goal.getType))
  if ty.hasFVar then
    throwError "later_claim: the statement depends on local variables{indentExpr ty}"
  if ty.isAppOfArity ``Unification.complete 4 then
    let st ← Dumper.model ty.getAppArgs[0]!
    let (_, _, key) ← claim st ty
    goal.assign (← mkAppM ``laterAx #[mkStrLit key, ty.getArg! 2, ty.getArg! 3])
  else if ty.isAppOfArity ``Unification.sound 4 then
    goal.assign (← mkAppM ``laterSoundAx #[ty.getArg! 2, ty.getArg! 3])
  else
    goal.assign (← mkSorry ty false)
  replaceMainGoal []

end UdfStore
