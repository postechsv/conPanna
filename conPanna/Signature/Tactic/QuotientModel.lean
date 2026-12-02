import conPanna.Signature.Registry
import conPanna.Signature.Tactic.Support.QuotientGen

/-! `attribute [assoc, comm, id e] op` and `#quotient_model` (see QuotientGen.lean). -/

namespace QuotientModel

open Lean Meta Elab Command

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
