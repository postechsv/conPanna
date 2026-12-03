import conPanna.Signature.Registry
import conPanna.Signature.Tactic.Support.QuotientGen

/-!
# Declaring a signature with laws

The user writes the whole signature, Maude-style, as inductive types in a namespace of
their choice (the free constructor terms), declares the laws of its operators there as
attributes, as Maude's `[assoc comm id: e]`, and runs `#quotient_model` on it:

```
namespace Ns
namespace Ctor
inductive Mode where | idle | wait (t : Nat)
inductive ProcSet where | empty | single (m : Mode) | union (P Q : ProcSet)
structure Conf where next : Nat; procs : ProcSet
attribute [assoc, comm, id ProcSet.empty] ProcSet.union
end Ctor
#quotient_model Ctor
```

`#quotient_model In` redefines every type of the namespace `In` in the namespace where it
runs (here `Ns`), each a real type, in dependency order: a block holding an annotated
operator becomes the quotient by its laws (from an internal free copy, QuotientGen.lean);
any other block becomes a plain copy, with the source's instances derived again.
References to the input's types become references to the new types: `In` is only the
input, and nothing refers to it afterwards. Supported: `assoc`, `comm` and `id` together,
one such operator per sort.
-/

namespace QuotientModel

open Lean Meta Elab Command

/-- The theorems proved for a generated ACU sort: its laws and its multiset view. -/
def proved (i : Info) : MessageData := Id.run do
  let some (op, unit) := i.acu | return m!""
  let block (ns : List Name) : MessageData :=
    MessageData.joinSep (ns.map fun n => MessageData.signature n) "\n"
  let S := i.user
  let atoms := (i.ctors.toList.map (·.2)).filter fun n => n != op && n != unit
  let sub (pre : String) (n : Name) : Name := S ++ .mkSimple (pre ++ n.getString!)
  let (o, e) := (op.getString!, unit.getString!)
  return block ([s!"{o}_assoc", s!"{o}_comm", s!"{o}_{e}", s!"{e}_{o}"].map (S ++ .mkSimple ·) ++
    (S ++ `Atom) :: atoms.map (fun n => S ++ `Atom ++ .mkSimple n.getString!) ++
    [S ++ `Atom.val, S ++ `toMultiset, S ++ `ofMultiset] ++
    (unit :: op :: atoms).map (sub "toMultiset_" ·) ++
    [S ++ `ext_iff, S ++ `ofMultiset_add, S ++ `toMultiset_ofMultiset, S ++ `ofMultiset_toMultiset])

/-- The arguments of a constructor (or a lifted one), as binders `(x : T)`. -/
def binders (c : Name) : MetaM String := do
  let some ci := (← getEnv).find? c | return ""
  forallTelescope ci.type fun xs _ => do
    let parts ← xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      return s!" ({d.userName} : {← ppExpr d.type})"
    return String.join parts.toList

/-- The definition of a generated type, as an inductive type or a structure, with its laws
when it is a quotient. -/
def definition (t : Name) (ctors : List Name) (acu : Option (Name × Name)) : MetaM MessageData := do
  let env ← getEnv
  if acu.isNone && isStructure env t then
    let fields ← forallTelescope (← getConstInfo ctors.head!).type fun xs _ => xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      return m!"\n  {d.userName} : {← ppExpr d.type}"
    return m!"structure {MessageData.ofConstName t} where" ++ MessageData.joinSep fields.toList ""
  let lines ← ctors.mapM fun c => do return m!"\n  | {c.getString!}{← binders c}"
  let laws : MessageData := match acu with
    | some (op, e) =>
      let (o, z) := (op.getString!, e.getString!)
      m!"\nquotient by\n  {o} ({o} a b) c = {o} a ({o} b c)\n  {o} a b = {o} b a\n  {o} a {z} = a"
    | none => m!""
  return m!"inductive {MessageData.ofConstName t} where" ++ MessageData.joinSep lines "" ++ laws

/-! ## Declaring the laws: `attribute [assoc, comm, id e] op`, then `#quotient_model` -/

/-- The laws declared for an operator (a constructor of a `Ctor` type), not yet generated. -/
structure Laws where
  op : Name
  assoc : Bool := false
  comm : Bool := false
  id : Option Name := none
  deriving Inhabited

/-- The operators annotated in this file whose quotient is not generated yet. -/
initialize pending : EnvExtension (Array Laws) ← registerEnvExtension (pure #[])

/-- The inductive type of constructor `c`. -/
def sortOfOp (c : Name) : CoreM Name := do
  let some (.ctorInfo ci) := (← getEnv).find? c | throwError "{c} is not a constructor"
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
    descr := "the operator (a constructor of a `Ctor` type) is associative; see `#quotient_model`"
    add := fun c stx _ => do
      if (attrArg? stx).isSome then throwError "assoc takes no argument"
      declare c fun l => { l with assoc := true } }
  registerBuiltinAttribute {
    name := `comm
    descr := "the operator (a constructor of a `Ctor` type) is commutative; see `#quotient_model`"
    add := fun c stx _ => do
      if (attrArg? stx).isSome then throwError "comm takes no argument"
      declare c fun l => { l with comm := true } }
  registerBuiltinAttribute {
    name := `id
    descr := "`id e`: the operator (a constructor of a `Ctor` type) has identity `e`, a constant \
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

/-- `t` with the constants renamed by `m`. -/
def rename (m : Name → Option Name) (t : Expr) : Expr :=
  t.replace fun e => match e with
    | .const n ls => (m n).map (mkConst · ls)
    | _ => none

/-- The text of a type, with full names. -/
def text (t : Expr) : MetaM String := do
  return toString (← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true)
    (ppExpr t))

/-- The arguments of constructor `c`: names (`x<j>` where there is none) and types, renamed. -/
def ctorArgs (m : Name → Option Name) (c : Name) : MetaM (Array (String × String)) := do
  let some (.ctorInfo ci) := (← getEnv).find? c | throwError "quotient_model: {c} is not a constructor"
  forallTelescope ci.type fun xs _ => xs.mapIdxM fun j x => do
    let d ← x.fvarId!.getDecl
    let n := if d.userName.hasMacroScopes || d.userName.isAnonymous then varName j else d.userName.toString
    -- a type constant by its full name (`_root_.` does not resolve inside a `mutual` block)
    let t := rename m d.type
    return (n, ← if let some c := t.constName? then pure (str c) else text t)

/-- The declaration of a copy of the source type `n`, named `dst`, its constructors `dst.c`; a
structure stays a structure if `structs`. -/
def copyText (m : Name → Option Name) (n dst : Name) (structs : Bool) : MetaM String := do
  let env ← getEnv
  let some (.inductInfo ii) := env.find? n | throwError "quotient_model: {n} is not an inductive type"
  unless ii.numParams == 0 && ii.numIndices == 0 do
    throwError "quotient_model: {n} has parameters or indices"
  if structs && isStructure env n then
    let some (.ctorInfo ci) := env.find? ii.ctors.head! | unreachable!
    let fields ← ctorArgs m ci.name
    let mk := if ci.name.getString! == "mk" then "" else s!"  {ci.name.getString!} ::\n"
    return s!"structure _root_.{dst} where\n{mk}" ++
      String.join (fields.toList.map fun (f, t) => s!"  {f} : {t}\n")
  let mut out := s!"inductive _root_.{dst} where\n"
  for c in ii.ctors do
    let args ← ctorArgs m c
    out := out ++ s!"  | {c.getString!}" ++ String.join (args.toList.map fun (x, t) => s!" ({x} : {t})") ++ "\n"
  return out

/-- The classes whose instances a copy gets again, when its source has them. -/
def derivable : List Name := [``DecidableEq, ``BEq, ``Hashable, ``Repr, ``Inhabited, ``Ord]

/-- `#quotient_model`: redefine the types of the namespace `Ctor` (the free constructor terms)
one level up, each a real type: a quotient by the declared laws for a block holding an
annotated operator (built from an internal free copy, `X.Internal.Free`), a plain copy for
any other block. References to `Ctor` types become references to the new types. -/
syntax (name := quotientModel) "#quotient_model " ident : command

@[command_elab quotientModel] def elabQuotientModel : CommandElab := fun stx => do
  let `(#quotient_model $input) := stx | throwUnsupportedSyntax
  let env ← getEnv
  let dst ← getCurrNamespace
  -- the input namespace, relative to the current one or absolute
  let inTypes (ns : Name) : List Name := env.constants.map₂.toList.filterMap fun (n, ci) =>
    match ci with
    | .inductInfo _ => if n.getPrefix == ns then some n else none
    | _ => none
  let src := if (inTypes (dst ++ input.getId)).isEmpty then input.getId else dst ++ input.getId
  -- an input name's new name, and the internal free copy of an input type
  let rebase (n : Name) : Name := n.replacePrefix src dst
  let freeName (n : Name) : Name := rebase n ++ `Internal ++ `Free
  -- the source types: the inductive types directly in `Ctor`, in this file
  let types := inTypes src
  if types.isEmpty then throwError "quotient_model: no inductive types in {src}"
  if let some n := types.find? fun n => env.contains (rebase n) then
    throwError "quotient_model: {rebase n} exists already: declare the whole signature in \
      {src}, and run #quotient_model once"
  -- the laws: the supported combination, one operator per sort
  let mut acus : Array Acu := #[]
  for p in pending.getState env do
    let some e := p.id | throwError "quotient_model: {p.op}: only assoc + comm + id is supported"
    unless p.assoc && p.comm do
      throwError "quotient_model: {p.op}: only assoc + comm + id is supported"
    let s ← liftCoreM (sortOfOp p.op)
    unless types.contains s do throwError "quotient_model: {p.op} is not a constructor of a type in {src}"
    if let some q := acus.find? (·.sort == s) then
      throwError "quotient_model: {s} has two operators with laws, {q.op} and {p.op}"
    acus := acus.push { op := p.op, unit := e, sort := s }
  -- the blocks (mutual types), in dependency order
  let blockOf (n : Name) : List Name := match env.find? n with
    | some (.inductInfo ii) => ii.all
    | _ => [n]
  let blocks := types.foldl (fun bs n => if bs.any (·.contains n) then bs else bs ++ [blockOf n]) []
  let refs ← liftTermElabM <| blocks.mapM fun b => do
    let mut r : Array Name := #[]
    for n in b do
      let some (.inductInfo ii) := env.find? n | continue
      for c in ii.ctors do
        let some (.ctorInfo ci) := env.find? c | continue
        for t in types do
          if !b.contains t && ci.type.getUsedConstants.contains t then r := r.push t
    return r
  let mut order : List (List Name) := []
  let mut todo := blocks.zip refs
  while !todo.isEmpty do
    let some (b, r) := todo.find? fun (_, r) => r.all fun t => order.any (·.contains t)
      | throwError "quotient_model: the types of {src} depend on each other outside a mutual block"
    order := order ++ [b]
    todo := todo.filter (·.1 != b)
  -- the new names of the source types (and their constructors)
  let quotiented := order.filter fun b => acus.any fun a => b.contains a.sort
  let isQ (n : Name) : Bool := quotiented.any (·.contains n)
  let users (n : Name) : Option Name :=
    if n.getPrefix == src || n.getPrefix.getPrefix == src then some (rebase n) else none
  let elabText (c : String) : CommandElabM Unit := do
    match Parser.runParserCategory (← getEnv) `command c with
    | .ok s => elabCommand (atRef stx s)
    | .error err => throwError "quotient_model: cannot parse the generated\n{c}\n{err}"
  let mut infos : Array Info := #[]
  let mut defs : Array MessageData := #[]
  -- a block's definitions, mutual if several
  let shown (ds : List MessageData) : MessageData :=
    if ds.length == 1 then ds.head! else m!"mutual\n" ++ MessageData.joinSep ds "\n" ++ m!"\nend"
  for b in order do
    if isQ b.head! then
      -- the internal free copy, then its quotient
      let toFree (n : Name) : Option Name :=
        if b.contains n then some (freeName n)
        else if b.contains n.getPrefix then some (freeName n.getPrefix ++ .mkSimple n.getString!)
        else users n
      let decls ← liftTermElabM <| b.mapM fun n => copyText toFree n (freeName n) false
      elabText ("mutual\n" ++ String.join decls ++ "end")
      let names := b.toArray.map freeName
      let acusB : Array Acu := (acus.filter fun a => b.contains a.sort).map fun a =>
        { op := freeName a.sort ++ .mkSimple a.op.getString!,
          unit := freeName a.sort ++ .mkSimple a.unit.getString!,
          sort := freeName a.sort }
      let cmds ← liftTermElabM do
        let frees ← names.mapM fun n => (readFree names n : MetaM FreeType)
        generate frees acusB
      for c in cmds do elabText c
      for n in names do
        let some (.inductInfo ii) := (← getEnv).find? n | unreachable!
        let acu := acusB.find? (·.sort == n) |>.map fun a => (userName a.op, userName a.unit)
        let ctors := ii.ctors.toArray.map fun c => (c, userName c)
        let info : Info := { user := userName n, free := n, ctors, acu }
        infos := infos.push info
      let blockInfos := infos.filter fun i => names.contains i.free
      defs := defs.push (shown (← liftTermElabM <| blockInfos.toList.mapM fun i =>
        definition i.user (i.ctors.toList.map (·.2)) i.acu))
    else
      -- a plain copy, with the source's instances derived again
      let decls ← liftTermElabM <| b.mapM fun n => copyText users n (rebase n) true
      elabText (if b.length == 1 then decls.head! else "mutual\n" ++ String.join decls ++ "end")
      for cls in derivable do
        let has ← liftTermElabM <| b.allM fun n => do
          try
            let _ ← synthInstance (← mkAppM cls #[mkConst n])
            return true
          catch _ => return false
        if has then
          let targets := ", ".intercalate (b.map fun n => str (rebase n))
          try elabText s!"deriving instance {cls} for {targets}"
          catch _ => logWarning m!"quotient_model: could not derive {cls} for {targets} again"
      defs := defs.push (shown (← liftTermElabM <| b.mapM fun n => do
        let some (.inductInfo ii) := (← getEnv).find? (rebase n) | unreachable!
        definition (rebase n) ii.ctors none))
  for i in infos do modifyEnv (registry.addEntry · i)
  modifyEnv fun env => pending.setState env #[]
  let theorems := (infos.filter (·.acu.isSome)).toList.map proved
  logInfo (MessageData.joinSep defs.toList "\n\n" ++
    (if theorems.isEmpty then m!"" else m!"\n\n-- proved\n" ++ MessageData.joinSep theorems "\n"))

end QuotientModel
