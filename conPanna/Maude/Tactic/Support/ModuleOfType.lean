import conPanna.Maude.Module
import conPanna.Signature.Registry

/-! Reading a Lean state type into a Maude module (`Module.lean`). -/

namespace Dumper

open Lean Meta Elab Command

abbrev M := StateT State MetaM

private def maudeSafe (s : String) : Bool :=
  !s.isEmpty && s.all fun c => !c.isWhitespace && !"()[]{},.`\"".contains c

private def last : Name → String
  | .str _ s => s
  | n => n.toString

private def sortName (n : Name) : MetaM String := do
  let s := last n
  unless maudeSafe s do throwError "dump: type name {n} is not a valid Maude sort name"
  return s

/-- The Maude sort of a Lean type, registering it on first sight. -/
partial def sortOf (t : Expr) : M String := do
  let t := (← instantiateMVars t).cleanupAnnotations
  if t.isConstOf ``Nat then return (← add "Nat" .nat t)
  if t.isConstOf ``Bool then return (← add "Bool" .bool t)
  let some c := t.getAppFn.constName? | throwError "dump: unsupported type {t}"
  let env ← getEnv
  -- a generated sort, or the free type it is generated from
  if let some i := QuotientModel.info? env c <|> QuotientModel.ofFree? env c then
    let s ← sortName i.user
    if !(← get).sorts.any (·.name == s) then
      let bag ← match i.acu with
        | some (o, u) => pure (some (last o, last u))
        | none => pure none
      modify fun st => { st with todo := st.todo.push i.free }
      return ← add s (.quot i.user bag) (mkConst i.user)
    return s
  match env.find? c with
  | some (.inductInfo info) =>
    unless info.numParams == 0 && info.numIndices == 0 && t.isConst do
      throwError "dump: {c} has parameters or indices"
    let s ← sortName c
    if !(← get).sorts.any (·.name == s) then
      modify fun st => { st with todo := st.todo.push c }
    add s (.ind c) t
  | some (.defnInfo _) =>
    let some v ← unfoldDefinition? t | throwError "dump: unsupported type {t}"
    sortOf v.headBeta
  | _ => throwError "dump: unsupported type {t}"
where
  add (s : String) (k : Kind) (t : Expr) : M String := do
    match (← get).sorts.find? (·.name == s) with
    | some _ => return s
    | none =>
      modify fun st => { st with sorts := st.sorts.push ⟨s, k, t⟩ }
      return s

/-- The constructors of an inductive type, as Maude operators: of a generated sort, its free
type's constructors, standing for their lifted counterparts. -/
def ctorsOf (c : Name) : M Unit := do
  let env ← getEnv
  let some (.inductInfo info) := env.find? c | unreachable!
  let qi := QuotientModel.ofFree? env c
  let s ← sortName (qi.map (·.user) |>.getD c)
  let isStruct := isStructure env c && qi.isNone
  for k in info.ctors do
    let some (.ctorInfo ci) := env.find? k | unreachable!
    let args ← forallTelescope ci.type fun xs _ => xs.toList.mapM fun x => do
      let ty ← inferType x
      if (← isProp ty) || ty.isSort || ty.isForall then
        throwError "dump: field of {k} has unsupported type {ty}"
      return ty
    let args ← args.mapM sortOf
    let name := if isStruct then s else last k
    unless maudeSafe name do throwError "dump: constructor name {k} is not a valid Maude operator name"
    let lean := match qi with
      | some i => (i.ctors.find? (·.1 == k)).map (·.2.toString) |>.getD k.toString
      | none => k.toString
    let (attrs, bag) := match qi.bind (·.acu) with
      | some (o, u) =>
        if lean == o.toString then (s!"ctor assoc comm id: {last u}", true)
        else ("ctor", lean == u.toString)
      | none => ("ctor", false)
    let op : Op := { name, args, result := s, attrs, lean, origin := lean, bag }
    modify fun st => { st with ops := st.ops.push op }

def collect (root : Expr) : M Unit := do
  discard <| sortOf root
  while true do
    let st ← get
    let some c := st.todo.back? | break
    set { st with todo := st.todo.pop }
    ctorsOf c

/-- Make operator names unique and distinct from Maude's own. Constructors of different sorts
may share a name (Maude accepts this for unrelated sorts, but here a name identifies its
operator), and a constructor may be named like a Maude built-in (`none`, `true`): such names
are qualified with their sort, `name-Sort`. -/
def finish : M Unit := do
  let orig := (← get).ops
  let shared (n : String) : Bool :=
    orig.any fun o => o.origin != "" && o.name == n &&
      orig.any fun o' => o'.origin != "" && o'.name == n && o'.result != o.result
  -- Maude's own names (its built-in constructors) are qualified too
  let reserved := ["0", "s_", "true", "false", "none", "__"]
  let rename (n sort : String) : String :=
    if shared n || (reserved.contains n && orig.any (fun o => o.origin != "" && o.name == n)) then
      s!"{n}-{sort}" else n
  let ops := orig.map fun o =>
    let attrs := match o.attrs.splitOn "id: " with
      | [pre, u] => pre ++ "id: " ++ rename u o.result
      | _ => o.attrs
    { o with name := rename o.name o.result, attrs }
  let sorts := (← get).sorts.map fun s => match s.kind with
    | .quot user (some (u, z)) => { s with kind := .quot user (some (rename u s.name, rename z s.name)) }
    | _ => s
  modify fun st => { st with ops, sorts }
  for o in ops do
    if ops.any fun o' => o'.name == o.name && o'.result != o.result && o.origin != "" then
      throwError "dump: operator name {o.name} is used by two constructors ({o.origin})"
    if ["0", "s_", "true", "false", "none", "__"].contains o.name && o.origin != "" then
      throwError "dump: constructor {o.origin} clashes with a reserved Maude name"

/-- The constructor model of state type `root`. -/
def model (root : Expr) : MetaM State := do
  let ((), st) ← (do collect root; finish).run {}
  return st

end Dumper
