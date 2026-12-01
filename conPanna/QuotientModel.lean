import Lean
import Mathlib.Data.Multiset.Fold

/-!
# Quotient models of signatures with ACU operators

The user declares, Maude-style, the sorts that need equations as free inductive types in a
`Free` namespace (mutual if they are cyclic): an operator with laws is an ordinary
constructor. Its laws are attributes, as Maude's `[assoc comm id: empty]`, one line per
operator; `#quotient_model` then generates the quotients of everything declared so far:

```
attribute [assoc, comm, id Ns.Free.Forest.empty] Ns.Free.Forest.union
#quotient_model
```

The sorts are the mutual blocks of the annotated operators (here `Ns.Free.Tree` and
`Ns.Free.Forest`, if they are mutual). For each, `Ns.Free.X`, it generates the type `Ns.X` of
its values modulo the declared laws, closed under all constructors. Supported: `assoc`,
`comm` and `id` together, one such operator per sort.

* `Ns.X.Rel`: the generating relation; `Ns.X`: the quotient;
* `Ns.X.c`: each constructor `Ns.Free.X.c`, lifted to the quotient;
* for an ACU sort `S` with operator `op` and identity `e`: the laws `Ns.S.op_assoc`,
  `op_comm`, `op_e`, `e_op` (as Mathlib's `add_assoc`, `add_comm`, `add_zero`, `zero_add`);
  the atoms `Ns.S.Atom` (one case per constructor other than the operator and its
  identity); the multiset view `Ns.S.toMultiset : Ns.S → Multiset Ns.S.Atom` with its
  inverse `Ns.S.ofMultiset`, the bridge lemmas `toMultiset_<c>` and `Ns.S.ext_iff`;
* under `Ns.X.Internal`: what the tools use (the relation, the views, `unbuildAtom`), not
  meant for users.

The command prints the signatures of the public declarations, for the user to use in rules
and proofs.
-/

namespace QuotientModel

open Lean Meta Elab Command

/-- A constructor of a free type: its full name, its arguments' types, and their source text
(as free types, and with the signature's free types replaced by their quotients). -/
structure Ctor where
  name : Name
  args : Array Expr
  raw : Array String := #[]
  user : Array String := #[]
  /-- the arguments' names in the user's declaration (`x<j>` where there is none) -/
  vars : Array String := #[]

/-- One free type of the signature. -/
structure FreeType where
  name : Name
  ctors : Array Ctor

/-- The name of the generated type or constant for a free one: `Ns.Free.X.c ↦ Ns.X.c`. -/
def userName (n : Name) : Name :=
  (n.components.filter (· != `Free)).foldl (· ++ ·) Name.anonymous

def str (n : Name) : String := n.toString

/-- The source text of a type, with full names; free types of the signature become their
quotients. -/
def typeText (free : Array Name) (ty : Expr) : MetaM String := do
  if let some c := ty.constName? then
    if free.contains c then return str (userName c)
  let fmt ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true) (ppExpr ty)
  return toString fmt

def varName (i : Nat) : String := s!"x{i}"

def readFree (free : Array Name) (n : Name) : MetaM FreeType := do
  let some (.inductInfo info) := (← getEnv).find? n | throwError "quotient_model: {n} is not an inductive type"
  unless info.numParams == 0 && info.numIndices == 0 do throwError "quotient_model: {n} has parameters"
  let ctors ← info.ctors.toArray.mapM fun c => do
    let some (.ctorInfo ci) := (← getEnv).find? c | unreachable!
    forallTelescope ci.type fun xs _ => do
      let args ← xs.mapM inferType
      let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName
      let vars := names.mapIdx fun j n =>
        if n.isAnonymous || n.hasMacroScopes || (names.filter (· == n)).size > 1 then varName j
        else n.toString
      return { name := c, args, raw := ← args.mapM (typeText #[]), user := ← args.mapM (typeText free), vars }
  return { name := n, ctors }

/-- An ACU operator: its constructor and its identity's. -/
structure Acu where
  op : Name
  unit : Name
  sort : Name


/-- The generated commands. -/
def generate (frees : Array FreeType) (acus : Array Acu) : MetaM (Array String) := do
  let freeNames := frees.map (·.name)
  let isFree (e : Expr) : Option Name := e.constName?.filter freeNames.contains
  let rel (n : Name) : String := str (userName n ++ `Internal ++ `Rel)
  let mut cmds : Array String := #[]
  -- 1. the relation
  let mut relText := "mutual\n"
  for ft in frees do
    relText := relText ++ s!"inductive _root_.{rel ft.name} : {str ft.name} → {str ft.name} → Prop\n"
    if let some a := acus.find? (·.sort == ft.name) then
      let u := str a.op; let e := str a.unit
      relText := relText ++
        s!"  | assoc (a b c : {str ft.name}) : {rel ft.name} ({u} ({u} a b) c) ({u} a ({u} b c))\n" ++
        s!"  | comm (a b : {str ft.name}) : {rel ft.name} ({u} a b) ({u} b a)\n" ++
        s!"  | unit (a : {str ft.name}) : {rel ft.name} ({u} a {e}) a\n"
    for c in ft.ctors do
      for i in [0:c.args.size] do
        let some argFree := isFree c.args[i]! | continue
        let binders := (List.range c.args.size).filter (· != i) |>.map fun j =>
          s!"\{{varName j} : {c.raw[j]!}}"
        let argsL := (List.range c.args.size).map fun j => if j == i then "a" else varName j
        let argsR := (List.range c.args.size).map fun j => if j == i then "b" else varName j
        relText := relText ++
          s!"  | {c.name.getString!}_{i} {" ".intercalate binders} \{a b : {str argFree}} : " ++
          s!"{rel argFree} a b → {rel ft.name} ({str c.name} {" ".intercalate argsL}) " ++
          s!"({str c.name} {" ".intercalate argsR})\n"
  cmds := cmds.push (relText ++ "end")
  -- 2. the quotients
  for ft in frees do
    cmds := cmds.push (s!"/-- `{str ft.name}` modulo the declared laws. -/\n" ++
      s!"def _root_.{str (userName ft.name)} := Quot {rel ft.name}")
  -- 3. the lifted constructors
  for ft in frees do
    for c in ft.ctors do
      let n := c.args.size
      let argTys := c.user
      let body := s!"Quot.mk {rel ft.name} ({str c.name}{String.join ((List.range n).map (s!" {varName ·}"))})"
      -- innermost first: a quotient argument is lifted, with its respect proof
      let mut term := body
      for i' in [0:n] do
        let i := n - 1 - i'
        match isFree c.args[i]! with
        | none => term := s!"(fun {varName i} => {term})"
        | some _ =>
          let rest := (List.range n).filter (· > i)
          let funext := if rest.isEmpty then "" else
            s!"funext {" ".intercalate (rest.map varName)}; "
          let inds := String.join (rest.filterMap fun j =>
            (isFree c.args[j]!).map fun _ => s!"induction {varName j} using Quot.ind; ")
          let pf := s!"(by intro _ _ h; {funext}{inds}exact Quot.sound ({rel ft.name}.{c.name.getString!}_{i} h))"
          term := s!"(Quot.lift (fun {varName i} => {term}) {pf})"
      -- named arguments, so that signatures show the user's names
      let named := (List.range n).map fun j => s!"({c.vars[j]!} : {argTys[j]!})"
      let ty := " → ".intercalate (named ++ [str (userName ft.name)])
      cmds := cmds.push (s!"/-- The constructor `{str c.name}`, on the quotient. -/\n" ++
        s!"def _root_.{str (userName c.name)} : {ty} := {term}")
  -- 4. ACU laws, atoms, the multiset view
  for a in acus do
    let S := str (userName a.sort)
    let u := str (userName a.op); let e := str (userName a.unit)
    -- the laws are named after the operator and its identity, as Mathlib's `add_assoc`
    let opN := a.op.getString!; let unN := a.unit.getString!
    let some ft := frees.find? (·.name == a.sort) | throwError "quotient_model: {a.sort} is not listed"
    cmds := cmds ++ #[
      s!"/-- `{u}` is associative. -/\n" ++
      s!"theorem _root_.{S}.{opN}_assoc (a b c : {S}) : {u} ({u} a b) c = {u} a ({u} b c) := by\n" ++
      s!"  induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind\n" ++
      s!"  exact Quot.sound ({rel a.sort}.assoc _ _ _)",
      s!"/-- `{u}` is commutative. -/\n" ++
      s!"theorem _root_.{S}.{opN}_comm (a b : {S}) : {u} a b = {u} b a := by\n" ++
      s!"  induction a using Quot.ind; induction b using Quot.ind\n" ++
      s!"  exact Quot.sound ({rel a.sort}.comm _ _)",
      s!"/-- `{e}` is a right identity of `{u}`. -/\n" ++
      s!"theorem _root_.{S}.{opN}_{unN} (a : {S}) : {u} a {e} = a := by\n" ++
      s!"  induction a using Quot.ind\n" ++
      s!"  exact Quot.sound ({rel a.sort}.unit _)",
      s!"/-- `{e}` is a left identity of `{u}`. -/\n" ++
      s!"theorem _root_.{S}.{unN}_{opN} (a : {S}) : {u} {e} a = a := by\n" ++
      s!"  rw [{S}.{opN}_comm, {S}.{opN}_{unN}]",
      s!"instance : Std.Associative {u} := ⟨{S}.{opN}_assoc⟩",
      s!"instance : Std.Commutative {u} := ⟨{S}.{opN}_comm⟩",
      s!"instance : Std.LawfulIdentity {u} {e} where\n  left_id := {S}.{unN}_{opN}\n  right_id := {S}.{opN}_{unN}"]
    -- atoms
    let atoms := ft.ctors.filter fun c => c.name != a.op && c.name != a.unit
    let mut atomText := s!"/-- The atoms of `{S}`: its values built by neither `{u}` nor `{e}`. -/\n" ++
      s!"inductive _root_.{S}.Atom where\n"
    for c in atoms do
      let bs := (List.range c.args.size).map fun j => s!"({c.vars[j]!} : {c.user[j]!})"
      atomText := atomText ++ s!"  | {c.name.getString!} {" ".intercalate bs}\n"
    cmds := cmds.push atomText
    let atomAlts := String.join (atoms.toList.map fun c =>
      let xs := String.join ((List.range c.args.size).map (s!" {varName ·}"))
      s!"\n  | .{c.name.getString!}{xs} => {str (userName c.name)}{xs}")
    -- with no atoms, a definition by cases has no cases: `nomatch`
    let noAtoms := if atoms.isEmpty then " := fun x => nomatch x" else ""
    cmds := cmds.push (s!"/-- An atom as a value. -/\n" ++
      s!"def _root_.{S}.Atom.val : {S}.Atom → {S}{atomAlts}{noAtoms}")
    -- the view on free terms
    let wrap (c : Ctor) (j : Nat) : String :=
      match isFree c.args[j]! with
      | some f => s!"(Quot.mk {rel f} {varName j})"
      | none => varName j
    let toAlts := String.join (ft.ctors.toList.map fun c =>
      let xs := String.join ((List.range c.args.size).map (s!" {varName ·}"))
      if c.name == a.unit then s!"\n  | .{c.name.getString!} => 0"
      else if c.name == a.op then s!"\n  | .{c.name.getString!} x0 x1 => {S}.Internal.toMS x0 + {S}.Internal.toMS x1"
      else s!"\n  | .{c.name.getString!}{xs} => \{{S}.Atom.{c.name.getString!}{String.join ((List.range c.args.size).map (s!" {wrap c ·}"))}}")
    cmds := cmds.push s!"def _root_.{S}.Internal.toMS : {str a.sort} → Multiset {S}.Atom{toAlts}"
    let opN := a.op.getString!
    let respAlts := String.join (ft.ctors.toList.map fun c =>
      String.join ((List.range c.args.size).filterMap fun j =>
        (isFree c.args[j]!).map fun f =>
          if c.name == a.op then s!"\n  | _, _, .{opN}_{j} h => by simp [{S}.Internal.toMS, {S}.Internal.toMS_respects h]"
          else if f == a.sort then s!"\n  | _, _, .{c.name.getString!}_{j} h => by simp [{S}.Internal.toMS, Quot.sound h]"
          else s!"\n  | _, _, .{c.name.getString!}_{j} h => by simp [{S}.Internal.toMS, Quot.sound h]"))
    cmds := cmds ++ #[
      s!"theorem _root_.{S}.Internal.toMS_respects : \{a b : {str a.sort}} → {rel a.sort} a b → {S}.Internal.toMS a = {S}.Internal.toMS b\n" ++
      s!"  | _, _, .assoc .. => by simp [{S}.Internal.toMS, Multiset.add_assoc]\n" ++
      s!"  | _, _, .comm .. => by simp [{S}.Internal.toMS, Multiset.add_comm]\n" ++
      s!"  | _, _, .unit .. => by simp [{S}.Internal.toMS]" ++ respAlts,
      s!"/-- The multiset of atoms of a value. -/\n" ++
      s!"def _root_.{S}.toMultiset : {S} → Multiset {S}.Atom := Quot.lift {S}.Internal.toMS fun _ _ h => {S}.Internal.toMS_respects h",
      s!"def _root_.{S}.Internal.addAtom (x : {S}.Atom) (a : {S}) : {S} := {u} x.val a",
      s!"instance : LeftCommutative {S}.Internal.addAtom :=\n" ++
      s!"  ⟨fun x y a => by simp only [{S}.Internal.addAtom]; rw [← {S}.{opN}_assoc, {S}.{opN}_comm x.val, {S}.{opN}_assoc]⟩",
      s!"/-- The value of a multiset of atoms: their union. -/\n" ++
      s!"def _root_.{S}.ofMultiset (m : Multiset {S}.Atom) : {S} := Multiset.foldr {S}.Internal.addAtom {e} m",
      s!"@[simp] theorem _root_.{S}.toMultiset_{a.unit.getString!} : {S}.toMultiset {e} = 0 := rfl",
      s!"@[simp] theorem _root_.{S}.toMultiset_{opN} (a b : {S}) :\n" ++
      s!"    {S}.toMultiset ({u} a b) = {S}.toMultiset a + {S}.toMultiset b := by\n" ++
      s!"  induction a using Quot.ind; induction b using Quot.ind; rfl"]
    for c in atoms do
      let xs := String.join ((List.range c.args.size).map (s!" {c.vars[·]!}"))
      let bs := (List.range c.args.size).map fun j => s!"({c.vars[j]!} : {c.user[j]!})"
      let inds := String.join ((List.range c.args.size).filterMap fun j =>
        (isFree c.args[j]!).map fun _ => s!"induction {c.vars[j]!} using Quot.ind; ")
      cmds := cmds.push (s!"@[simp] theorem _root_.{S}.toMultiset_{c.name.getString!} {" ".intercalate bs} :\n" ++
        s!"    {S}.toMultiset ({str (userName c.name)}{xs}) = \{{S}.Atom.{c.name.getString!}{xs}} := by\n" ++
        s!"  {inds}rfl")
    let ofAlts := String.join (ft.ctors.toList.map fun c =>
      let xs := String.join ((List.range c.args.size).map (s!" {varName ·}"))
      if c.name == a.unit then s!"\n  | .{c.name.getString!} => rfl"
      else if c.name == a.op then
        s!"\n  | .{opN} x0 x1 => by rw [{S}.Internal.toMS, {S}.ofMultiset_add, {S}.Internal.ofMultiset_toMS x0, {S}.Internal.ofMultiset_toMS x1]; rfl"
      else s!"\n  | .{c.name.getString!}{xs} => by simp [{S}.Internal.toMS, {S}.ofMultiset, {S}.Internal.addAtom, {S}.Atom.val, {S}.{opN}_{unN}]; rfl")
    cmds := cmds ++ #[
      s!"/-- `ofMultiset` turns `+` into `{u}`. -/\n" ++
      s!"theorem _root_.{S}.ofMultiset_add (m n : Multiset {S}.Atom) :\n" ++
      s!"    {S}.ofMultiset (m + n) = {u} ({S}.ofMultiset m) ({S}.ofMultiset n) := by\n" ++
      s!"  induction m using Multiset.induction_on with\n" ++
      s!"  | empty => simp [{S}.ofMultiset, {S}.{unN}_{opN}]\n" ++
      s!"  | cons x m ih =>\n" ++
      s!"    simp only [Multiset.cons_add, {S}.ofMultiset, Multiset.foldr_cons, {S}.Internal.addAtom] at ih ⊢\n" ++
      s!"    rw [ih, {S}.{opN}_assoc]",
      s!"theorem _root_.{S}.Internal.ofMultiset_toMS : (a : {str a.sort}) → {S}.ofMultiset ({S}.Internal.toMS a) = Quot.mk {rel a.sort} a" ++ ofAlts,
      s!"/-- A value is the union of its atoms. -/\n" ++
      s!"theorem _root_.{S}.ofMultiset_toMultiset (a : {S}) : {S}.ofMultiset ({S}.toMultiset a) = a := by\n" ++
      s!"  induction a using Quot.ind with\n" ++
      s!"  | mk a => exact {S}.Internal.ofMultiset_toMS a",
      s!"/-- Two values are equal when their atoms are. -/\n" ++
      s!"theorem _root_.{S}.ext_iff \{a b : {S}} : a = b ↔ {S}.toMultiset a = {S}.toMultiset b :=\n" ++
      s!"  ⟨congrArg _, fun h => by rw [← {S}.ofMultiset_toMultiset a, h, {S}.ofMultiset_toMultiset]⟩",
      s!"theorem _root_.{S}.toMultiset_val : (x : {S}.Atom) → {S}.toMultiset x.val = \{x}" ++
        String.join (atoms.toList.map fun c => s!"\n  | .{c.name.getString!} .. => {S}.toMultiset_{c.name.getString!} ..") ++
        noAtoms,
      s!"/-- The atoms of the union of a multiset of atoms. -/\n" ++
      s!"theorem _root_.{S}.toMultiset_ofMultiset (m : Multiset {S}.Atom) : {S}.toMultiset ({S}.ofMultiset m) = m := by\n" ++
      s!"  induction m using Multiset.induction_on with\n" ++
      s!"  | empty => rfl\n" ++
      s!"  | cons x m ih =>\n" ++
      s!"    simp only [{S}.ofMultiset, Multiset.foldr_cons, {S}.Internal.addAtom] at ih ⊢\n" ++
      s!"    rw [{S}.toMultiset_{opN}, {S}.toMultiset_val, ih, Multiset.singleton_add]",
      s!"/-- The atom of a value that is a single atom. -/\n" ++
      s!"noncomputable def _root_.{S}.Internal.unbuildAtom (a : {S}) : Option {S}.Atom :=\n" ++
      s!"  open Classical in if h : ∃ x, {S}.toMultiset a = \{x} then Option.some h.choose else Option.none",
      s!"theorem _root_.{S}.Internal.unbuildAtom_val (x : {S}.Atom) : {S}.Internal.unbuildAtom x.val = some x := by\n" ++
      s!"  have h : ∃ y, {S}.toMultiset x.val = \{y} := ⟨x, {S}.toMultiset_val x⟩\n" ++
      s!"  rw [{S}.Internal.unbuildAtom, dif_pos h]\n" ++
      s!"  exact congrArg Option.some (Multiset.singleton_inj.1 (h.choose_spec.symm.trans ({S}.toMultiset_val x)))"]
    for c in atoms do
      let xs := String.join ((List.range c.args.size).map (s!" {varName ·}"))
      let bs := (List.range c.args.size).map fun j => s!"({varName j} : {c.user[j]!})"
      cmds := cmds.push (s!"@[simp] theorem _root_.{S}.Internal.unbuildAtom_{c.name.getString!} {" ".intercalate bs} :\n" ++
        s!"    {S}.Internal.unbuildAtom ({str (userName c.name)}{xs}) = Option.some ({S}.Atom.{c.name.getString!}{xs}) :=\n" ++
        s!"  {S}.Internal.unbuildAtom_val ({S}.Atom.{c.name.getString!}{xs})")
  -- 5. views of the other sorts: their constructors, read off a value
  for ft in frees do
    if acus.any (·.sort == ft.name) then continue
    let X := str (userName ft.name)
    let mut viewText := s!"inductive _root_.{X}.Internal.View where\n"
    for c in ft.ctors do
      let bs := (List.range c.args.size).map fun j => s!"({varName j} : {c.user[j]!})"
      viewText := viewText ++ s!"  | {c.name.getString!} {" ".intercalate bs}\n"
    cmds := cmds.push viewText
    let wrap (c : Ctor) (j : Nat) : String :=
      match isFree c.args[j]! with
      | some f => s!"(Quot.mk {rel f} {varName j})"
      | none => varName j
    let alts := String.join (ft.ctors.toList.map fun c =>
      let xs := String.join ((List.range c.args.size).map (s!" {varName ·}"))
      s!"\n  | .{c.name.getString!}{xs} => {X}.Internal.View.{c.name.getString!}{String.join ((List.range c.args.size).map (s!" {wrap c ·}"))}")
    cmds := cmds.push s!"def _root_.{X}.Internal.viewFree : {str ft.name} → {X}.Internal.View{alts}"
    let respAlts := String.join (ft.ctors.toList.map fun c =>
      String.join ((List.range c.args.size).filterMap fun j =>
        (isFree c.args[j]!).map fun _ =>
          s!"\n  | _, _, .{c.name.getString!}_{j} h => by simp [{X}.Internal.viewFree, Quot.sound h]"))
    let header := s!"theorem _root_.{X}.Internal.viewFree_respects : \{a b : {str ft.name}} → {rel ft.name} a b → {X}.Internal.viewFree a = {X}.Internal.viewFree b"
    cmds := cmds.push (if respAlts.isEmpty then header ++ " := fun h => nomatch h" else header ++ respAlts)
    cmds := cmds.push (s!"/-- The constructor of a value, with its arguments. -/\n" ++
      s!"def _root_.{X}.Internal.toView : {X} → {X}.Internal.View := Quot.lift {X}.Internal.viewFree fun _ _ h => {X}.Internal.viewFree_respects h")
    for c in ft.ctors do
      let xs := String.join ((List.range c.args.size).map (s!" {varName ·}"))
      let bs := (List.range c.args.size).map fun j => s!"({varName j} : {c.user[j]!})"
      let inds := String.join ((List.range c.args.size).filterMap fun j =>
        (isFree c.args[j]!).map fun _ => s!"induction {varName j} using Quot.ind; ")
      cmds := cmds.push (s!"@[simp] theorem _root_.{X}.Internal.toView_{c.name.getString!} {" ".intercalate bs} :\n" ++
        s!"    {X}.Internal.toView ({str (userName c.name)}{xs}) = {X}.Internal.View.{c.name.getString!}{xs} := by\n" ++
        s!"  {inds}rfl")
  -- 6. sizes: on the free types (a constructor adds 1, an ACU operator adds, its identity
  -- is 0), kept by the relation, lifted; the quotient's `SizeOf`, and a lemma per constructor
  let isOp (c : Name) : Bool := acus.any (·.op == c)
  let isUnit (c : Name) : Bool := acus.any (·.unit == c)
  let sizeF (n : Name) : String := str (userName n ++ `Internal ++ `sizeF)
  let argSize (c : Ctor) (j : Nat) : String :=
    match isFree c.args[j]! with
    | some f => s!"({sizeF f} {varName j})"
    | none => s!"(sizeOf {varName j})"
  let mut sizeText := "mutual\n"
  for ft in frees do
    sizeText := sizeText ++ s!"noncomputable def _root_.{sizeF ft.name} : {str ft.name} → Nat\n"
    for c in ft.ctors do
      let xs := String.join ((List.range c.args.size).map (s!" {varName ·}"))
      let rhs := if isUnit c.name then "0"
        else if isOp c.name then s!"{argSize c 0} + {argSize c 1}"
        else String.join ((List.range c.args.size).map fun j => s!" + {argSize c j}") |> ("1" ++ ·)
      sizeText := sizeText ++ s!"  | .{c.name.getString!}{xs} => {rhs}\n"
  cmds := cmds.push (sizeText ++ "end")
  let mut respText := "mutual\n"
  for ft in frees do
    let header := s!"theorem _root_.{sizeF ft.name}_respects : \{a b : {str ft.name}} → {rel ft.name} a b → " ++
      s!"{sizeF ft.name} a = {sizeF ft.name} b"
    let mut alts := ""
    if acus.any (·.sort == ft.name) then
      alts := alts ++ s!"\n  | _, _, .assoc .. => by simp only [{sizeF ft.name}]; omega" ++
        s!"\n  | _, _, .comm .. => by simp only [{sizeF ft.name}]; omega" ++
        s!"\n  | _, _, .unit .. => by simp only [{sizeF ft.name}]; omega"
    for c in ft.ctors do
      for j in [0:c.args.size] do
        let some f := isFree c.args[j]! | continue
        alts := alts ++ s!"\n  | _, _, .{c.name.getString!}_{j} h => by simp only [{sizeF ft.name}, {sizeF f}_respects h]"
    respText := respText ++ (if alts.isEmpty then header ++ " := fun h => nomatch h" else header ++ alts) ++ "\n"
  cmds := cmds.push (respText ++ "end")
  for ft in frees do
    let X := str (userName ft.name)
    cmds := cmds ++ #[
      s!"/-- The size of a value: its constructors, counted (the ACU operators and identities add
nothing). -/\n" ++
      s!"noncomputable def _root_.{X}.Internal.size : {X} → Nat :=\n  Quot.lift {sizeF ft.name} fun _ _ h => {sizeF ft.name}_respects h",
      s!"noncomputable instance : SizeOf {X} := ⟨{X}.Internal.size⟩"]
  for ft in frees do
    let X := str (userName ft.name)
    for c in ft.ctors do
      let xs := String.join ((List.range c.args.size).map (s!" {varName ·}"))
      let bs := (List.range c.args.size).map fun j => s!"({varName j} : {c.user[j]!})"
      let inds := String.join ((List.range c.args.size).filterMap fun j =>
        (isFree c.args[j]!).map fun _ => s!"induction {varName j} using Quot.ind; ")
      let rhs := if isUnit c.name then "0"
        else if isOp c.name then "sizeOf x0 + sizeOf x1"
        else String.join ((List.range c.args.size).map fun j => s!" + sizeOf {varName j}") |> ("1" ++ ·)
      cmds := cmds.push (s!"theorem _root_.{X}.Internal.sizeOf_{c.name.getString!} {" ".intercalate bs} :\n" ++
        s!"    sizeOf ({str (userName c.name)}{xs}) = {rhs} := by\n  {inds}rfl")
  return cmds

/-! ## The registry: what the tools need to know about a generated sort -/

/-- A generated sort: its free type, each constructor's lifted counterpart, and, for an ACU
sort, the lifted operator and identity. -/
structure Info where
  user : Name
  free : Name
  ctors : Array (Name × Name)
  acu : Option (Name × Name) := none
  deriving Inhabited

initialize registry : SimplePersistentEnvExtension Info (NameMap Info) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m i => m.insert i.user i
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m i => m.insert i.user i) m) {} }

/-- The generated sort `n`, if it is one. -/
def info? (env : Environment) (n : Name) : Option Info := (registry.getState env).find? n

/-- The generated sort whose free type is `n`, if any. -/
def ofFree? (env : Environment) (n : Name) : Option Info :=
  (registry.getState env).foldl (fun acc _ i => if i.free == n then some i else acc) none

/-- Generated syntax is parsed from text, so its positions are offsets into that text, not into
the user's file. Give every node the command's position, as synthetic (not original) source:
the editor then shows no tokens, hovers or highlighting at stray places of the file. -/
partial def atRef (ref : Syntax) : Syntax → Syntax
  | .node _ k args => .node (SourceInfo.fromRef ref) k (args.map (atRef ref))
  | .atom _ v => .atom (SourceInfo.fromRef ref) v
  | .ident _ r v p => .ident (SourceInfo.fromRef ref) r v p
  | .missing => .missing

/-- What the user can use of a generated sort: the signatures of its public declarations,
as Lean declared them (the internals, under `Internal`, are left out). -/
def summary (i : Info) : MessageData :=
  let c (n : Name) : MessageData := .ofConstName n
  let block (ns : List Name) : MessageData :=
    MessageData.joinSep (ns.map fun n => MessageData.signature n) "\n"
  let S := i.user
  let ctors := i.ctors.toList.map (·.2)
  match i.acu with
  | none =>
    m!"-- {c S}: {c i.free}, its arguments taken modulo the laws of their sorts\n" ++
    block (S :: ctors)
  | some (op, unit) =>
    let sub (pre : String) (n : Name) : Name := S ++ .mkSimple (pre ++ n.getString!)
    let atoms := ctors.filter fun n => n != op && n != unit
    m!"-- {c S}: {c i.free} modulo {c op} associative, commutative, with identity {c unit}.\n" ++
    m!"-- Think of it as a multiset of atoms: `=` is equality of those multisets.\n" ++
    block (S :: ctors) ++
    m!"\n\n-- the laws (`ac_rfl` proves equalities modulo them)\n" ++
    let law (n : String) : Name := S ++ .mkSimple n
    let (o, e) := (op.getString!, unit.getString!)
    block [law s!"{o}_assoc", law s!"{o}_comm", law s!"{o}_{e}", law s!"{e}_{o}"] ++
    m!"\n\n-- the atoms and the multiset view\n" ++
    block ((S ++ `Atom) :: atoms.map (fun n => S ++ `Atom ++ .mkSimple n.getString!) ++
      [S ++ `Atom.val, S ++ `toMultiset, S ++ `ofMultiset]) ++
    m!"\n\n-- the bridge (simp lemmas)\n" ++
    block ((unit :: op :: atoms).map (sub "toMultiset_" ·)) ++
    m!"\n\n-- more on the view\n" ++
    block [S ++ `ext_iff, S ++ `ofMultiset_add, S ++ `toMultiset_ofMultiset,
      S ++ `ofMultiset_toMultiset]

/-! ## Declaring the laws: `attribute [assoc, comm, id e] op`, then `#quotient_model` -/

/-- The laws declared for an operator (a constructor of a free type), not yet generated. -/
structure Laws where
  op : Name
  assoc : Bool := false
  comm : Bool := false
  id : Option Name := none
  deriving Inhabited

/-- The operators annotated in this file whose quotient is not generated yet. -/
initialize pending : EnvExtension (Array Laws) ← registerEnvExtension (pure #[])

/-- The inductive type of constructor `c`, which must not be generated already. -/
def sortOfOp (c : Name) : CoreM Name := do
  let some (.ctorInfo ci) := (← getEnv).find? c | throwError "{c} is not a constructor"
  if (ofFree? (← getEnv) ci.induct).isSome then
    throwError "{c}: the quotient of {ci.induct} is already generated"
  return ci.induct

/-- Record a law of operator `c`. -/
def declare (c : Name) (f : Laws → Laws) : CoreM Unit := do
  let s ← sortOfOp c
  -- an operator with laws combines two terms of its sort: `S → S → S`
  let some (.ctorInfo ci) := (← getEnv).find? c | unreachable!
  let binary ← MetaM.run' <| forallTelescope ci.type fun xs r => do
    let ok ← xs.allM fun x => return (← inferType x).isConstOf s
    return xs.size == 2 && ok && r.isConstOf s
  unless binary do throwError "{c}: an operator with laws must have type {s} → {s} → {s}"
  modifyEnv fun env => pending.modifyState env fun ps =>
    match ps.findIdx? (·.op == c) with
    | some i => ps.modify i f
    | none => ps.push (f { op := c })

/-- The argument of an attribute `attr arg`, if any. -/
def attrArg? (stx : Syntax) : Option Syntax := stx[1].getOptional?

initialize
  registerBuiltinAttribute {
    name := `assoc
    descr := "the operator (a constructor of a free type) is associative; see `#quotient_model`"
    add := fun c stx _ => do
      if (attrArg? stx).isSome then throwError "assoc takes no argument"
      declare c fun l => { l with assoc := true } }
  registerBuiltinAttribute {
    name := `comm
    descr := "the operator (a constructor of a free type) is commutative; see `#quotient_model`"
    add := fun c stx _ => do
      if (attrArg? stx).isSome then throwError "comm takes no argument"
      declare c fun l => { l with comm := true } }
  registerBuiltinAttribute {
    name := `id
    descr := "`id e`: the operator (a constructor of a free type) has identity `e`, a constant \
      of its sort; see `#quotient_model`"
    add := fun c stx _ => do
      let some arg := attrArg? stx | throwError "id needs the identity: `id e`"
      unless arg.isIdent do throwError "id: the identity must be a constant"
      let e ← realizeGlobalConstNoOverloadWithInfo arg
      let s ← sortOfOp c
      let some (.ctorInfo ei) := (← getEnv).find? e | throwError "id: {e} is not a constructor"
      unless ei.induct == s && ei.numFields == 0 do
        throwError "id: {e} must be a constant constructor of {s}"
      declare c fun l => { l with id := some e } }

/-- `#quotient_model`: generate the quotients for the laws declared so far in this file. The
sorts are the mutual blocks of the annotated operators. -/
syntax (name := quotientModel) "#quotient_model" : command

@[command_elab quotientModel] def elabQuotientModel : CommandElab := fun stx => do
  let ps := pending.getState (← getEnv)
  if ps.isEmpty then
    throwError "quotient_model: no laws declared; annotate operators first, as in \
      `attribute [assoc, comm, id e] op`"
  -- the supported combination, and one operator per sort
  let mut acus : Array Acu := #[]
  for p in ps do
    let some e := p.id | throwError "quotient_model: {p.op}: only assoc + comm + id is supported"
    unless p.assoc && p.comm do
      throwError "quotient_model: {p.op}: only assoc + comm + id is supported"
    let s ← liftCoreM (sortOfOp p.op)
    if let some q := acus.find? (·.sort == s) then
      throwError "quotient_model: {s} has two operators with laws, {q.op} and {p.op}"
    acus := acus.push { op := p.op, unit := e, sort := s }
  -- the sorts: the mutual blocks of the operators
  let mut names : Array Name := #[]
  for a in acus do
    let some (.inductInfo ii) := (← getEnv).find? a.sort | unreachable!
    for n in ii.all do
      unless names.contains n do names := names.push n
  let cmds ← liftTermElabM do
    let frees ← names.mapM fun n => (readFree names n : MetaM FreeType)
    generate frees acus
  for c in cmds do
    match Parser.runParserCategory (← getEnv) `command c with
    | .ok s => elabCommand (atRef stx s)
    | .error err => throwError "quotient_model: cannot parse the generated\n{c}\n{err}"
  -- register the generated sorts
  let infos ← names.mapM fun n => do
    let some (.inductInfo ii) := (← getEnv).find? n | unreachable!
    let acu := acus.find? (·.sort == n) |>.map fun a => (userName a.op, userName a.unit)
    return ({ user := userName n, free := n, ctors := ii.ctors.toArray.map (fun c => (c, userName c)), acu } : Info)
  for i in infos do modifyEnv (registry.addEntry · i)
  modifyEnv fun env => pending.setState env #[]
  logInfo (MessageData.joinSep (infos.toList.map summary) "\n\n")

end QuotientModel
