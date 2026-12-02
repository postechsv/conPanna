import conPanna.Maude.Tactic.Support.ModuleOfType
import conPanna.Signature.Tactic.Support.QuotientGen
import conPanna.Certification.Checker.DeepTerm

/-!
The reflection model of a state type (documentation/reflection-design.md, §5), generated
from its constructor model (`Maude/Module.lean`): the sorts' types, one `Op` per constructor
with its inverse, a tag per constructor, and the ACU sorts; the laws hold by `rfl`.
-/

namespace Reflect.Tac

open Lean Meta Elab

/-! ## The model -/

structure OpInfo where
  maude : String
  args : Array Nat
  res : Nat
  /-- Lean text: the build function, the inverse, and the tag pattern. -/
  build : String
  unbuild : String
  pat : String
  /-- Of a generated sort: the function reading the constructor's arguments off the sort's
  view (`unbuild` is it, after the view), and the view's lemma for this constructor. -/
  viewFn : String := ""
  viewLemma : String := ""
  /-- Its size weight, and the Lean proof of its size law (`Model.Lawful.size_build`). -/
  weight : Nat := 1
  sizeLaw : String := "fun _ => rfl"
deriving Inhabited

structure Tbl where
  st : Dumper.State
  sortIdx : Std.HashMap String Nat := {}
  sortText : Array String := #[]
  ops : Array OpInfo := #[]
  ctorOf : Std.HashMap Name Nat := {}
  opIdx : Std.HashMap String Nat := {}
  /-- ACU operators: bag sort index and its (generated) Lean type. -/
  acus : Array (Nat × String) := #[]
  acuOfSort : Std.HashMap Nat Nat := {}
  /-- Maude's names of each ACU operator and identity: the operator's index, and whether
  it is the operator (or the identity). -/
  acuName : Std.HashMap String (Nat × Bool) := {}
  /-- The same, by the lifted Lean constants. -/
  acuOf : Std.HashMap Name (Nat × Bool) := {}
  /-- Of a generated sort: its view (a function of the value) and the view's type. -/
  view : Std.HashMap Nat (String × String) := {}
  /-- The model and its laws, as constants. -/
  model : Expr := mkConst `none
  lawful : Expr := mkConst `none


def ppFull (e : Expr) : MetaM String := do
  return toString (← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true) (ppExpr e))

/-- The `i`-th component of a right-nested `k`-tuple `x`, as text. -/
def comp (x : String) (i k : Nat) : String :=
  let snds := (List.range i).foldl (fun acc _ => s!"(Prod.snd {acc})") x
  if i + 1 == k then snds else s!"(Prod.fst {snds})"

def tupleText (xs : List String) : String :=
  match xs with
  | [] => "()"
  | [x] => x
  | _ => "(" ++ ", ".intercalate xs ++ ")"

def mkTbl (st : Dumper.State) : MetaM Tbl := do
  let mut t : Tbl := { st }
  for s in st.sorts do
    t := { t with sortIdx := t.sortIdx.insert s.name t.sortText.size,
                  sortText := t.sortText.push (← ppFull s.type) }
  let sidx (n : String) : MetaM Nat := do
    let some i := t.sortIdx[n]? | throwError "reflect: unknown sort {n}"
    return i
  let env ← getEnv
  for o in st.ops do
    if o.origin == "" || o.bag then continue
    let ctor := o.origin.toName
    let k := o.args.length
    let xs := (List.range k).map fun i => comp "x" i k
    let build := if k == 0 then s!"fun _ => {ctor}" else s!"fun x => {ctor} {" ".intercalate xs}"
    let as := (List.range k).map (s!"a{·}")
    let args ← o.args.toArray.mapM sidx
    let res ← sidx o.result
    let some sort := st.sorts.find? (·.name == o.result) | throwError "reflect: unknown sort {o.result}"
    let c := match ctor with | .str _ s => s | n => n.toString
    let argComps := String.join ((List.range k).map fun i => s!" {comp "a" i k}")
    let info : OpInfo ← match sort.kind with
      | .quot user none =>
        -- a generated sort without equations at the top: read the constructor off its view
        let nctors := (st.ops.filter (·.result == o.result)).size
        let wild := if nctors > 1 then " | _ => Option.none" else ""
        let f := s!"(fun v : {user}.Internal.View => match v with | .{c} {" ".intercalate as} => Option.some {tupleText as}{wild})"
        pure { maude := o.name, args, res, build, unbuild := s!"fun y => {f} ({user}.Internal.toView y)",
               pat := s!".{c} ..", viewFn := f, viewLemma := s!"{user}.Internal.toView_{c}",
               sizeLaw := s!"fun a => {user}.Internal.sizeOf_{c}{argComps}" }
      | .quot user (some _) =>
        -- an atom of an ACU sort: read it off a single-atom value
        let f := s!"(fun v : Option {user}.Atom => match v with | Option.some (.{c} {" ".intercalate as}) => Option.some {tupleText as} | _ => Option.none)"
        pure { maude := o.name, args, res, build, unbuild := s!"fun y => {f} ({user}.Internal.unbuildAtom y)",
               pat := s!"Option.some (.{c} ..)", viewFn := f, viewLemma := s!"{user}.Internal.unbuildAtom_{c}",
               sizeLaw := s!"fun a => {user}.Internal.sizeOf_{c}{argComps}" }
      | _ =>
        let some (.ctorInfo ci) := env.find? ctor | throwError "reflect: {ctor} is not a constructor"
        let some (.inductInfo ii) := env.find? ci.induct | throwError "reflect: {ctor}"
        let wild := if ii.ctors.length > 1 then " | _ => Option.none" else ""
        pure { maude := o.name, args, res, build,
               unbuild := s!"fun y => match y with | {ctor} {" ".intercalate as} => Option.some {tupleText as}{wild}",
               pat := s!"{ctor} .." }
    t := { t with ctorOf := t.ctorOf.insert ctor t.ops.size, opIdx := t.opIdx.insert o.name t.ops.size,
                  ops := t.ops.push info }
  for s in st.sorts do
    match s.kind with
    | .nat =>
      let n ← sidx s.name
      let z : OpInfo := { maude := "0", args := #[], res := n, build := "fun _ => Nat.zero", unbuild := "fun y => match y with | 0 => Option.some () | _ => Option.none", pat := "0", weight := 0 }
      let sc : OpInfo := { maude := "s_", args := #[n], res := n, build := "fun x => Nat.succ x", unbuild := "fun y => match y with | n + 1 => Option.some n | _ => Option.none", pat := "_ + 1",
                           sizeLaw := "fun x => Nat.add_comm x 1" }
      for o in [z, sc] do
        t := { t with opIdx := t.opIdx.insert o.maude t.ops.size }
        t := { t with ops := t.ops.push o }
    | .bool =>
      let b ← sidx s.name
      for v in ["true", "false"] do
        let o : OpInfo := { maude := v, args := #[], res := b, build := s!"fun _ => {v}", unbuild := s!"fun y => match y with | {v} => Option.some () | _ => Option.none", pat := v }
        t := { t with opIdx := t.opIdx.insert v t.ops.size }
        t := { t with ops := t.ops.push o }
    | .quot user bag =>
      let si ← sidx s.name
      match bag with
      | none => t := { t with view := t.view.insert si (s!"{user}.Internal.toView", s!"{user}.Internal.View") }
      | some (u, z) =>
        let i := t.acus.size
        let lifted (m : String) : Name :=
          (st.ops.find? fun o => o.name == m && o.result == s.name).map (·.origin.toName) |>.getD .anonymous
        t := { t with acus := t.acus.push (si, user.toString),
                      acuOfSort := t.acuOfSort.insert si i,
                      acuName := (t.acuName.insert u (i, true)).insert z (i, false),
                      acuOf := (t.acuOf.insert (lifted u) (i, true)).insert (lifted z) (i, false),
                      view := t.view.insert si (s!"{user}.Internal.unbuildAtom", s!"Option {user}.Atom") }
    | _ => pure ()
  return t

/-- Elaborate `text` at type `ty` and add it as an auxiliary definition. -/
def auxDef (text : String) (ty : Expr) (base : Option Name := none) (suffix : String := "") :
    TermElabM Expr := do
  let stx ← IO.ofExcept (Parser.runParserCategory (← getEnv) `term text)
  -- the text's positions are not the user's file's: place it at the current command
  let e ← Term.elabTermEnsuringType (QuotientModel.atRef (← getRef) stx) ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "reflect: could not elaborate{indentExpr e}"
  let name ← match base with
    | some b => pure (b ++ suffix.toName)
    | none => mkAuxDeclName `_reflect
  addDecl (.defnDecl { name, levelParams := [], type := ty, value := e,
                       hints := .regular 0, safety := .safe })
  return mkConst name

/-- The model as constants: `T`, `tag`, the model, its laws. -/
def mkModel (t : Tbl) (base : Option Name := none) : TermElabM Tbl := do
  let Tty ← mkArrow (mkConst ``Nat) (mkSort levelOne)
  let alts := (t.sortText.toList.zipIdx.map fun (s, i) => s!" | {i} => {s}")
  let T ← auxDef s!"fun s => match s with{String.join alts} | _ => Unit" Tty base "T"
  let tagTy ← withLocalDeclD `s (mkConst ``Nat) fun s => do
    mkForallFVars #[s] (← mkArrow (mkApp T s) (mkConst ``Nat))
  let mut tagAlts := ""
  for (_, si) in t.sortIdx.toList do
    let os := t.ops.toList.zipIdx.filter fun (o, _) => o.res == si
    if os.isEmpty then continue
    let inner := String.join (os.map fun (o, i) => s!" | {o.pat} => {i}")
    tagAlts := tagAlts ++ match t.view[si]? with
      | some (v, vty) =>
        -- a generated sort: match on its view (an ACU sort's also meets non-atoms)
        let dflt := if t.acuOfSort.contains si then " | _ => 0" else ""
        s!" | {si} => fun (y : {t.sortText[si]!}) => (fun v : {vty} => match v with{inner}{dflt}) ({v} y)"
      | none => s!" | {si} => fun (y : {t.sortText[si]!}) => (match y with{inner})"
  let tag ← auxDef s!"fun s => match s with{tagAlts} | _ => fun _ => 0" tagTy base "tag"
  let opTy ← mkAppM ``Reflect.Op #[T]
  let opsText := ", ".intercalate (t.ops.toList.map fun o =>
    let ub := o.unbuild.replace "fun y =>" s!"fun (y : {t.sortText[o.res]!}) =>"
    s!"\{ args := {o.args.toList}, res := {o.res}, build := {o.build}, unbuild := {ub}, weight := {o.weight} }")
  let ops ← auxDef s!"[{opsText}]" (← mkAppM ``List #[opTy]) base "ops"
  let acuTy ← mkAppM ``Reflect.AcuOp #[T]
  -- an ACU operator's lifted operator and identity
  let liftedOf (i : Nat) (isUnion : Bool) : String :=
    (t.acuOf.toList.find? fun (_, (j, u)) => j == i && u == isUnion).map (·.1.toString) |>.getD ""
  let short (n : String) : String := (n.splitOn ".").getLast!
  let acusText := ", ".intercalate (t.acus.toList.zipIdx.map fun ((b, X), i) =>
    s!"\{ bag := {b}, plus := {liftedOf i true}, zero := {liftedOf i false}, " ++
    s!"Atom := {X}.Atom, toBag := {X}.toMultiset, ofBag := {X}.ofMultiset }")
  let acus ← auxDef s!"[{acusText}]" (← mkAppM ``List #[acuTy]) base "acus"
  -- the size of a value: `sizeOf` (a quotient sort's is generated by `#quotient_model`)
  let sizeAlts := String.join (t.sortText.toList.zipIdx.map fun (s, i) =>
    s!" | {i} => fun (y : {s}) => sizeOf y")
  let size ← auxDef s!"fun s => match s with{sizeAlts} | _ => fun _ => 0" tagTy base "size"
  let model := mkAppN (mkConst ``Reflect.Model.mk) #[T, tag, ops, acus, size]
  let mname ← match base with
    | some b => pure (b ++ `model)
    | none => mkAuxDeclName `_reflect
  addDecl (.defnDecl { name := mname, levelParams := [], type := mkConst ``Reflect.Model, value := model,
                       hints := .regular 0, safety := .safe })
  let model := mkConst mname
  -- `AllL P [o₁, …, oₙ]` as `⟨p₁, …, ⟨pₙ, trivial⟩⟩`
  let allL (ps : List String) : String :=
    String.join (ps.map (s!"⟨{·}, ")) ++ "trivial" ++ String.join (ps.map fun _ => "⟩")
  -- a generated sort's laws: the view's lemma, through the function matching on the view
  let comps (o : OpInfo) : String :=
    String.join ((List.range o.args.size).map fun i => s!" {comp "a" i o.args.size}")
  let tagFn (o : OpInfo) : String := Id.run do
    let os := t.ops.toList.zipIdx.filter fun (p, _) => p.res == o.res
    let inner := String.join (os.map fun (p, i) => s!" | {p.pat} => {i}")
    let dflt := if t.acuOfSort.contains o.res then " | _ => 0" else ""
    let vty := (t.view[o.res]?.map (·.2)).getD ""
    return s!"(fun v : {vty} => match v with{inner}{dflt})"
  let unbuildLaws := t.ops.toList.map fun o =>
    if o.viewFn.isEmpty then "fun _ => rfl" else s!"fun a => congrArg {o.viewFn} ({o.viewLemma}{comps o})"
  let tagLaws := t.ops.toList.map fun o =>
    if o.viewFn.isEmpty then "fun _ => rfl" else s!"fun a => congrArg {tagFn o} ({o.viewLemma}{comps o})"
  let acuLaws := t.acus.toList.zipIdx.map fun ((b, X), i) =>
    let atomLaws := t.ops.toList.map fun o =>
      if o.res == b then "fun _ _ h => by cases h; simp"
      else "fun _ _ h => absurd (congrArg Sigma.fst h) (by simp)"
    s!"⟨{X}.toMultiset_ofMultiset, {X}.ofMultiset_toMultiset, " ++
    s!"{X}.toMultiset_{short (liftedOf i true)}, {X}.toMultiset_{short (liftedOf i false)}, {allL atomLaws}⟩"
  let sizeLaws := t.ops.toList.map (·.sizeLaw)
  let sizeAcuLaws := t.acus.toList.zipIdx.map fun ((_, X), i) =>
    s!"⟨{X}.Internal.sizeOf_{short (liftedOf i true)}, {X}.Internal.sizeOf_{short (liftedOf i false)}⟩"
  let lawText := s!"⟨{allL unbuildLaws}, {allL tagLaws}, {allL acuLaws}, {allL sizeLaws}, {allL sizeAcuLaws}⟩"
  let lawTy ← mkAppM ``Reflect.Model.Lawful #[model]
  let stx ← IO.ofExcept (Parser.runParserCategory (← getEnv) `term lawText)
  let pf ← Term.elabTermEnsuringType (QuotientModel.atRef (← getRef) stx) lawTy
  Term.synthesizeSyntheticMVarsNoPostponing
  let pf ← instantiateMVars pf
  let lname ← match base with
    | some b => do
      addDecl (.thmDecl { name := b ++ `lawful, levelParams := [], type := lawTy, value := pf })
      pure (b ++ `lawful)
    | none => mkAuxLemma [] lawTy pf
  return { t with model, lawful := mkConst lname }

/-- The reflection model's constants of state type `root`, `<root>.reflect.*`. -/
def baseOf (root : Expr) : Option Name := root.constName?.map (· ++ `reflect)

end Reflect.Tac
