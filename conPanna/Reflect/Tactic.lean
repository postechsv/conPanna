import conPanna.Reflect.Model
import conPanna.Reflect.Completeness
import conPanna.Reflect.Soundness
import conPanna.Unification.Tactics.udfParse
import conPanna.Unification.Tactics.udfStore

/-!
Certification by reflection (documentation/reflection-design.md): the tactics of the
certification obligations.

* `certify_comp` proves `complete P U` from the UDF certificate narrowing stored for the
  claim: one kernel evaluation of the checker `check` and `complete_of_check`.
* `certify_sound` proves `sound P U`: one kernel evaluation of `checkSound` (each unifier
  substituted into both sides, normalized modulo ACU) and `sound_of_check`.

Both mirror the goal as data (`mirrorGoal`): the model of its sorts (`T.reflect.model`,
which `#dump_model` defines), the problem and the unifiers as data terms mirroring the Lean
terms node for node, and their bridge to the goal by `rfl`. The proof is one auxiliary lemma
checked by the kernel alone, as `decide +kernel` does.
-/

namespace Reflect.Tac

open Lean Meta Elab Tactic Unification MaudeAdapter UdfFormat

/-! ## Data terms -/

def nat (n : Nat) : Expr := mkRawNatLit n

def list (ty : Expr) (xs : List Expr) : MetaM Expr := mkListLit ty xs

def termTy : Expr := mkConst ``Reflect.Term

def tvar (i : Nat) : Expr := mkApp (mkConst ``Reflect.Term.var) (nat i)

def tapp (f : Nat) (ts : List Expr) : MetaM Expr :=
  return mkApp2 (mkConst ``Reflect.Term.app) (nat f) (← list termTy ts)

def tacu (f : Nat) (ts : List Expr) : MetaM Expr :=
  return mkApp2 (mkConst ``Reflect.Term.acu) (nat f) (← list termTy ts)

private def natLit? (e : Expr) : Option Nat :=
  if let some n := e.rawNatLit? then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then e.appFn!.appArg!.rawNatLit?
  else none

/-- The data term mirroring Lean term `e`, node for node; `names` numbers its variables. -/
partial def mirror (t : Tbl) (names : FVarId → Option Nat) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let go := mirror t names
  if let .fvar id := e then
    let some n := names id | throwError "reflect: unexpected variable {e}"
    return tvar n
  let s ← sortOfType t.st (← inferType e)
  let some si := t.sortIdx[s]? | throwError "reflect: unknown sort {s}"
  let _ := si
  match (← sortInfo t.st s).kind with
  | .nat =>
    let z := t.opIdx["0"]!
    let sc := t.opIdx["s_"]!
    let succs (k : Nat) (b : Expr) : MetaM Expr := do
      let mut r := b
      for _ in [0:k] do r ← tapp sc [r]
      return r
    if let some k := natLit? e then return ← succs k (← tapp z [])
    if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Nat.add 2 then
      if let some k := natLit? e.appArg! then return ← succs k (← go e.appFn!.appArg!)
    if e.isAppOfArity ``Nat.succ 1 then return ← tapp sc [← go e.appArg!]
    if e.isConstOf ``Nat.zero then return ← tapp z []
  | .bool =>
    if e.isConstOf ``Bool.true then return ← tapp t.opIdx["true"]! []
    if e.isConstOf ``Bool.false then return ← tapp t.opIdx["false"]! []
  | .ind _ | .quot .. =>
    if let some c := e.getAppFn.constName? then
      -- an ACU operator or identity of a generated sort
      if let some (f, isUnion) := t.acuOf[c]? then
        if isUnion then return ← tacu f [← go e.appFn!.appArg!, ← go e.appArg!]
        return ← tacu f []
      if let some i := t.ctorOf[c]? then
        return ← tapp i (← e.getAppArgs.toList.mapM go)
  let e' ← whnfR e
  if e' != e then return ← go e'
  throwError "reflect: {e} is not a constructor term"

/-- The shape of a tuple type, over sort indices. -/
partial def shp (t : Tbl) : Shape → MetaM Expr
  | .leaf ty => do
    let s ← sortOfType t.st ty
    return mkApp (mkConst ``Reflect.Shp.leaf) (nat t.sortIdx[s]!)
  | .pair l r => return mkApp2 (mkConst ``Reflect.Shp.pair) (← shp t l) (← shp t r)
  | .unit => return mkConst ``Reflect.Shp.unit

/-! ## The certificate -/

/-- A UDF term as data. -/
partial def udfTerm (t : Tbl) (vidx : String → MetaM (Nat × Nat)) : UdfFormat.T → MetaM Expr
  | .var n => do return tvar (← vidx n).1
  | .app op args => do
    if let some (f, isUnion) := t.acuName[op]? then
      if isUnion then return ← tacu f (← args.toList.mapM (udfTerm t vidx))
      return ← tacu f []
    let some i := t.opIdx[op]? | throwError "reflect: unknown operator {op}"
    tapp i (← args.toList.mapM (udfTerm t vidx))

def intE (n : Int) : Expr :=
  if n ≥ 0 then mkApp (mkConst ``Int.ofNat) (nat n.toNat)
  else mkApp (mkConst ``Int.negSucc) (nat (n.natAbs - 1))

def natList (xs : List Nat) : MetaM Expr := list (mkConst ``Nat) (xs.map nat)

/-- Step ids in file order, and answer names. -/
def order (text : String) : Except String (Array String × Array String) := do
  let xs ← parseAll text
  let mut ids := #[]
  let mut ans := #[]
  for x in xs do
    let items := x.items
    match items[0]?.map (·.atom!) with
    | some "step" => ids := ids.push items[1]!.atom!
    | some "answers" => ans := items[1:].toArray.map fun a => a.items[1]!.atom!
    | _ => pure ()
  return (ids, ans)

/-- The certificate's steps as data. -/
def steps (t : Tbl) (udf : Udf) (ids ans : Array String) (vars : Std.HashMap String (Nat × Nat))
    (binderSorts : Array (Array Nat)) (sortsE : Expr) : MetaM (List Expr) := do
  let vidx (n : String) : MetaM (Nat × Nat) := do
    let some v := vars[n]? | throwError "reflect: unknown variable {n}"
    return v
  let sid (n : String) : MetaM Nat := do
    let some i := ids.findIdx? (· == n) | throwError "reflect: unknown step {n}"
    return i
  let term (x : Sx) : MetaM Expr := udfTerm t vidx (udf.sig.term x)
  ids.toList.mapM fun id => do
    let some st := udf.steps[id]? | throwError "reflect: no step {id}"
    let a := st.args
    let ps ← st.premises.toList.mapM sid
    let eq := ((kw a ":eq").map (·.nat!)).getD 0
    let C (n : Name) := mkConst (``Reflect.Rule ++ n)
    match st.rule with
    | "delete" => return mkApp2 (C `delete) (nat eq) (nat ps[0]!)
    | "decomp" => return mkApp2 (C `decomp) (nat eq) (nat ps[0]!)
    | "clash" => return mkApp (C `clash) (nat eq)
    | "elim" =>
      let (x, _) ← vidx ((kw a ":var").get!.atom!)
      return mkApp3 (C `elim) (nat eq) (nat x) (nat ps[0]!)
    | "cover" =>
      let an := (kw a ":answer").get!.atom!
      let some ai := ans.findIdx? (· == an) | throwError "reflect: unknown answer {an}"
      let w := (kw a ":witness").get!.items
      let bs := binderSorts[ai]!
      let mut ws : Array Expr := #[]
      for j in [0:bs.size] do
        let some p := w.find? (·.items[0]!.atom! == s!"#{j + 1}")
          | throwError "reflect: no witness for #{j + 1}"
        ws := ws.push (← term p.items[1]!)
      return mkApp2 (C `cover) (nat ai) (← list termTy ws.toList)
    | "abstract" =>
      let (x, _) ← vidx ((kw a ":var").get!.atom!)
      -- in the checker's normal form, as the state's terms
      let normT (k : String) : MetaM Expr := do
        return mkAppN (mkConst ``Reflect.norm) #[t.model, sortsE, ← term (kw a k).get!]
      return mkAppN (C `abstract) #[nat eq, nat x, ← normT ":term", ← normT ":lhs",
        ← normT ":rhs", nat ps[0]!]
    | "acu-solve" =>
      let some (f, _) := t.acuName[(kw a ":op").get!.atom!]? | throwError "reflect: unknown ACU operator"
      let i := (kw a ":eqs").get!.items[0]!.nat!
      -- the arguments, in normal form as the checker compares them with the state's
      -- summands (an alien may hold ACU subterms, which the producer orders its own way)
      let args := (kw a ":unknowns").get!.items.toList
      let unk ← args.mapM fun x => do
        return mkAppN (mkConst ``Reflect.norm) #[t.model, sortsE, ← term x]
      -- the multiplicities (checked by the checker) and, from them, the checker's order of
      -- the selections: a hint only, as the checker computes the selections itself
      let rows := (kw a ":rows").get!.items
      unless rows.size == 1 do throwError "reflect: only single-row systems"
      let heads := args.map fun x => match udf.sig.term x with
        | .app op _ => some op
        | .var _ => none
      let sh : Dio :=
        { mults := rows[0]!.items.toList.map (·.int!)
          nonVar := (kw a ":bounds").get!.items.toList.map (·.atom! == "1")
          clash := fun i j => match heads[i]?.join, heads[j]?.join with
            | some g, some h => g != h
            | _, _ => false }
      let basis := (kw a ":basis").get!.items.toList.map fun v => v.items.toList.map (·.nat!)
      -- the checker's basis is the certificate's in lexicographic order (the order in which
      -- it enumerates the solutions); the kernel computes it again and checks it
      let checkerBasis := basis.mergeSort fun u v => !decide (v < u)
      let ours (k : Nat) : Option Nat := checkerBasis.idxOf? basis[k]!
      -- each producer selection: its elements as the checker's (in the producer's order,
      -- which fixes the order of the pending equations), its new variables, its premise
      let given ← ((kw a ":selections").get!.items.toList.zip ps).mapM fun (sel, p) => do
        let S := (sel.items[1]!).items.toList.map (·.nat!)
        let some S' := S.mapM ours | throwError "reflect: a basis element is not minimal admissible"
        let zs ← (kw sel.items ":fresh").get!.items.toList.mapM fun z => do return (← vidx z.atom!).1
        return (S', zs, p)
      let selTy ← mkAppM ``Prod #[← mkAppM ``List #[mkConst ``Nat], ← mkAppM ``List #[mkConst ``Nat]]
      let mut sels : Array Expr := #[]
      let mut prem : Array Nat := #[]
      for C in sh.selectionsOf checkerBasis do
        let some (S', zs, p) := given.find? fun (S', _, _) => S'.length == C.length && S'.all C.contains
          | throwError "reflect: no premise for selection {C}"
        sels := sels.push (← mkAppM ``Prod.mk #[← natList S', ← natList zs])
        prem := prem.push p
      return mkAppN (C `acu) #[nat f, nat i, ← list termTy unk,
        ← list (mkConst ``Int) (sh.mults.map intE), ← list selTy sels.toList,
        ← natList prem.toList]
    | r => throwError "reflect: rule {r} not supported"

/-- The model of state type `root`: `root.reflect.model` if `#dump_model` defined it. -/
def loadModel (st : Dumper.State) (root : Expr) : TermElabM Tbl := do
  let t ← mkTbl st
  match baseOf root with
  | some b =>
    if (← getEnv).contains (b ++ `model) then
      return { t with model := mkConst (b ++ `model), lawful := mkConst (b ++ `lawful) }
    mkModel t
  | none => mkModel t

/-- A literal goal `complete P U` or `sound P U`, mirrored: the model, the claim (`Claim`),
its bridge to the goal (`Bridge`), and the sorts of the problem's and binders' variables. -/
structure Mirrored where
  t : Tbl
  claim : Expr
  bridge : Expr
  sorts : Array Nat
  binderSorts : Array (Array Nat)

instance : Inhabited Tbl := ⟨{ st := {} }⟩

instance : Inhabited Mirrored := ⟨⟨default, default, default, #[], #[]⟩⟩

def mirrorGoal (st : Dumper.State) (target : Expr) : TermElabM Mirrored := do
  let #[α, _, P, U] := target.getAppArgs | throwError "certify: not `complete P U` or `sound P U`"
  let t ← loadModel st α
  let M := t.model
  let us ← UdfStore.listElems U
  let body := (← whnf P).appArg!
  openProblem P fun shape xs _ lhs rhs => do
    let idx (id : FVarId) : Option Nat := xs.findIdx? (· == .fvar id)
    let L ← mirror t idx lhs
    let R ← mirror t idx rhs
    let sh ← shp t shape
    let sα := t.sortIdx[← sortOfType st (← inferType lhs)]!
    let sorts ← xs.mapM fun x => do return t.sortIdx[← sortOfType st (← inferType x)]!
    let lansTy := mkApp2 (mkConst ``Reflect.LAns) M sh
    let mut lans : Array Expr := #[]
    let mut ansE : Array Expr := #[]
    let mut binderSorts : Array (Array Nat) := #[]
    for u in us do
      let (bsh, img, bs) ← openUnifier shape u fun binder zs images => do
        let zidx (id : FVarId) : Option Nat := zs.findIdx? (· == .fvar id)
        let img ← images.mapM (mirror t zidx)
        let bs ← binder.leaves.toArray.mapM fun ty => do return t.sortIdx[← sortOfType st ty]!
        return (← shp t binder, ← list termTy img, bs)
      lans := lans.push (mkAppN (mkConst ``Reflect.LAns.mk) #[M, sh, bsh, img, (← whnf u).appArg!])
      ansE := ansE.push (mkApp2 (mkConst ``Reflect.Ans.mk) bsh img)
      binderSorts := binderSorts.push bs
    let claim := mkAppN (mkConst ``Reflect.Claim.mk) #[sh, L, R, ← list (mkConst ``Reflect.Ans) ansE.toList]
    -- the bridge: every fact by `rfl`, checked by the kernel
    let valTy := mkApp (mkConst ``Option [levelZero]) (mkApp (mkConst ``Reflect.Model.Val) M)
    let refl (a ty : Expr) := mkApp2 (mkConst ``Eq.refl [levelOne]) ty a
    let ctxTy (sh : Expr) := mkApp2 (mkConst ``Reflect.Shp.Ty) (mkApp (mkConst ``Reflect.Model.T) M) sh
    let evalAt (sh e : Expr) := mkAppN (mkConst ``Reflect.Model.eval)
      #[M, mkAppN (mkConst ``Reflect.Model.enc) #[M, sh, .bvar 0], e]
    let side (e : Expr) := Expr.lam `γ (ctxTy sh) (refl (evalAt sh e) valTy) .default
    let asE ← list lansTy lans.toList
    let has := refl (mkApp (mkConst ``Reflect.Claim.answers) claim) (← mkAppM ``List #[mkConst ``Reflect.Ans])
    let pre := mkAppN (mkConst ``Reflect.Bridge.mk) #[M, claim, nat sα, body, asE, side L, side R, has]
    let .forallE _ hUty _ _ ← inferType pre | throwError "certify: bridge shape"
    let Pfun := hUty.appFn!.appArg!
    -- `AllL P as`: one `rfl` per answer
    let mut pf := mkConst ``True.intro
    let mut rest : List Expr := []
    for a in lans.reverse do
      let tl ← list lansTy rest
      let bsh := a.getAppArgs[2]!
      let hx := Expr.lam `x (ctxTy bsh)
        (refl (mkAppN (mkConst ``List.map [levelZero, levelZero])
          #[termTy, valTy, mkAppN (mkConst ``Reflect.Model.eval)
            #[M, mkAppN (mkConst ``Reflect.Model.enc) #[M, bsh, .bvar 0]], a.getAppArgs[3]!])
          (← mkAppM ``List #[valTy])) .default
      pf := mkAppN (mkConst ``And.intro)
        #[mkApp Pfun a, mkApp3 (mkConst ``Reflect.AllL [levelZero]) lansTy Pfun tl, hx, pf]
      rest := a :: rest
    return { t, claim, bridge := mkApp pre pf, sorts, binderSorts }

/-- Close `goal` (of type `target`, closed) by `value`, checked by the kernel alone. -/
def closeByKernel (goal : MVarId) (target value : Expr) : TacticM Unit := do
  let name ← withOptions (Elab.async.set · false) do mkAuxLemma [] target value
  goal.assign (mkConst name)
  replaceMainGoal []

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
    if stp.rule == "abstract" then
      let z := (kw stp.args ":var").get!.atom!
      let some si := t.sortIdx[(kw stp.args ":sort").get!.atom!]?
        | throwError "certify_comp: unknown sort in abstract step"
      if !vars.contains z then
        vars := vars.insert z (sorts.size, si)
        sorts := sorts.push si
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
