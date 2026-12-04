import conPanna.Signature.Tactic.QuotientModel
import conPanna.Certification.Tactic.Support.DeepCertBuild

/-! `certify_comp` and `certify_sound` (see DeepCertBuild.lean). -/

namespace Reflect.Tac

open Lean Meta Elab Tactic Unification MaudeAdapter UdfFormat

/-- The Python side of a certificate missing from the store, relative to the project root. -/
def tool : System.FilePath := "producer/tools/udf.py"

/-- Prove `complete P U`: the kernel evaluates the checker on the UDF certificate narrowing
stored for this claim (or, if none, one the instrumented Maude produces now), and
`complete_of_check` concludes. -/
elab "certify_comp" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← zetaReduce (← instantiateMVars (← goal.getType))
  unless ty.isAppOfArity ``Unification.complete 4 do
    throwError "certify_comp: the goal is not `complete P U`"
  let st ← Dumper.model ty.getAppArgs[0]!
  Dumper.write st
  let (target, request, key) ← UdfStore.claim st ty
  let udfText ← match ← UdfStore.load? key with
    | some text => pure text
    | none => do
      logInfo m!"certify_comp: no stored certificate for this claim; running Maude"
      let reply ← callTool tool request
      IO.ofExcept (reply.getObjValAs? String "udf")
  let m ← mirrorGoal st target
  let t := m.t
  let udf ← IO.ofExcept (Udf.parse udfText)
  let (ids, ans) ← IO.ofExcept (order udfText)
  -- variables: the problem's, then the certificate's fresh bags
  let mut vars : Std.HashMap String (Nat × Nat) := {}
  let mut sorts := m.sorts
  for i in [0:sorts.size] do vars := vars.insert s!"X{i + 1}" (i, sorts[i]!)
  for id in ids do
    let some stp := udf.steps[id]? | throwError "certify_comp: no step {id}"
    if stp.rule == "purify" then
      let some (f, _) := t.acuName[(kw stp.args ":op").get!.atom!]?
        | throwError "certify_comp: unknown ACU operator"
      for z in (kw stp.args ":fresh").get!.items do
        if !vars.contains z.atom! then
          vars := vars.insert z.atom! (sorts.size, t.acus[f]!.1)
          sorts := sorts.push t.acus[f]!.1
    if stp.rule == "acu-solve" then
      let some (f, _) := t.acuName[(kw stp.args ":op").get!.atom!]?
        | throwError "certify_comp: unknown ACU operator"
      for sel in (kw stp.args ":selections").get!.items do
        for z in (kw sel.items ":fresh").get!.items do
          if !vars.contains z.atom! then
            vars := vars.insert z.atom! (sorts.size, t.acus[f]!.1)
            sorts := sorts.push t.acus[f]!.1
  let sortsE ← natList sorts.toList
  let stepsE ← steps t udf ids ans vars m.binderSorts sortsE
  let c := mkAppN (mkConst ``Reflect.Cert.mk)
    #[m.claim, sortsE, ← list (mkConst ``Reflect.Rule) stepsE]
  let hc := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``Bool.true)
  closeByKernel goal target
    (mkAppN (mkConst ``Reflect.complete_of_check) #[t.model, t.lawful, c, hc, m.bridge])

/-- Prove `sound P U`: the kernel checks that each unifier, substituted into both sides,
gives terms equal modulo ACU, and `sound_of_check` concludes. -/
elab "certify_sound" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← zetaReduce (← instantiateMVars (← goal.getType))
  unless ty.isAppOfArity ``Unification.sound 4 do
    throwError "certify_sound: the goal is not `sound P U`"
  let st ← Dumper.model ty.getAppArgs[0]!
  let (target, _) ← UdfStore.prepare st ty
  let m ← mirrorGoal st target
  let hc := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``Bool.true)
  closeByKernel goal target
    (mkAppN (mkConst ``Reflect.sound_of_check) #[m.t.model, m.t.lawful, m.claim, hc, m.bridge])

end Reflect.Tac
