-- SPDX-License-Identifier: MIT
import Lean
import Cada
import CadaTable
import CadaAudit.Layout

/-!
# Audit of what the cores compile to

Elaborating this file fails unless every function in an `Impl` module of `Cada` is
compiled to machine-word arithmetic, loads and stores of the caller's words, and
calls to other such functions. It reads the form Lean's compiler turns into C.

That form names every allocation, every closure, every boxed value and every
change of a reference count, and none of them is allowed. So a core allocates
nothing, and never keeps a second reference to the memory it changes in place.
Anything this file does not recognise is refused. So is a compiled constant: Lean
computes one in a module initialiser, which never runs in a linked core, so the
core would read 0.

Lean also emits a `_boxed` twin of each function, for calls through a closure. No
core makes one, so the linker drops the twins, and they are not read here. The
same goes for the splitters Lean makes for proofs about a `match`. Neither can be
exported, and a core function that calls one is refused.

A core has three primitives whose C text is written here, not by Lean. The audit holds
each to that text, to what it borrows, and to what proofs may know of it. It also refuses
`implemented_by`, which would run other code than the proofs are about.

A specification may be compiled, because the vectors and the examples run it. No core can
call it: it is not in an `Impl` module. Nothing written in a `Refinement` or `Theorems`
module of `Cada` or `CadaTable` may be compiled at all.
-/

namespace CadaAudit

open Cada
open Lean Elab Command IR

/-- Why an expression may not be in a core, if it may not. -/
def refusedExpr? (allowed : Name → Bool) : IR.Expr → Option String
  | .fap f _ => if allowed f then none else some s!"calls {f}"
  | .lit (.num _) => none
  | .lit (.str _) => some "holds a string"
  | .ctor .. | .reuse .. => some "builds an object"
  | .reset .. | .isShared _ => some "asks for a reference count"
  | .proj .. | .uproj .. | .sproj .. => some "reads a field of an object"
  | .pap .. => some "builds a closure"
  | .ap .. => some "calls a closure"
  | .box .. | .unbox _ => some "boxes a value"

/-- Everything a function's body may not contain but does. -/
partial def refusedIn (allowed : Name → Bool) : FnBody → List String
  | .vdecl _ _ e b => (refusedExpr? allowed e).toList ++ refusedIn allowed b
  | .jdecl _ _ v b => refusedIn allowed v ++ refusedIn allowed b
  | .case _ _ _ alts => alts.toList.flatMap fun
    | .ctor _ b | .default b => refusedIn allowed b
  | .ret _ | .jmp .. | .unreachable => []
  | .inc .. | .dec .. | .del .. => ["changes a reference count"]
  | .set .. | .setTag .. | .uset .. | .sset .. => ["writes to an object"]

/-- The compiled functions of a module. -/
def compiledDecls (env : Environment) (idx : ModuleIdx) : Array Decl :=
  let ir := declMapExt.getModuleIREntries env idx
  if ir.isEmpty then declMapExt.getModuleEntries env idx else ir

/-- The one name Lean gives a function's boxed twin. -/
def isBoxedTwin : Name → Bool
  | .str _ "_boxed" => true
  | _ => false

/-- The name Lean gives what it makes to prove things about a `match`. -/
def isSplitter : Name → Bool
  | .str f "_redArg" => isSplitter f
  | .str (.str _ m) "splitter" => m.startsWith "match_"
  | _ => false

/-- Whether Lean made a definition for a type or one of its constructors. -/
def madeForType (env : Environment) (n : Name) : Bool :=
  isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n ||
    match n with
    | .str p s => match env.find? p with
      | some (.inductInfo _) => ["ctorIdx", "toCtorIdx", "ctorElim"].contains s
      | some (.ctorInfo _) => s == "elim"
      | _ => false
    | _ => false

/-- Whether a compiled declaration was written by a person, so that `noncomputable` can
stop it. Lean gives what it makes from another declaration no place in the source. -/
def isWritten (env : Environment) (n : Name) : CoreM Bool := do
  if madeForType env n || (privateToUserName n).isInternal then return false
  return (← findDeclarationRanges? n).isSome

/-- The machine-word operations a core may use. Conversions to and from unbounded
numbers are left out, because a large one is an object. A product is C's `*`, and a
quotient C's `/` after a test for zero. -/
def wordOperations : List Name :=
  [``UInt64.add, ``UInt64.sub, ``UInt64.mul, ``UInt64.div,
   ``UInt64.land, ``UInt64.lor, ``UInt64.xor, ``UInt64.shiftLeft, ``UInt64.shiftRight,
   ``UInt64.decEq, ``UInt64.decLt, ``UInt64.decLe]

/-- Builds a list cell. -/
def plantedCell (x : UInt64) : List UInt64 := [x]

/-- Keeps a second reference to the memory it changes. -/
def plantedShare (m : Core.Mem) (h : 0 < m.size) : Core.Mem × Core.Mem := (m, m.set 0 1 h)

/-- Reads the memory other than by a load. -/
def plantedPeek (m : Core.Mem) : Array UInt64 := m.words.push 0

/-- Counts without bound. -/
def plantedCount (x : UInt64) : Nat := x.toNat

/-- A definition whose code is C text. Nothing proves that the text is right, so a change to
it must be made here too. -/
structure Primitive where
  /-- The definition. -/
  name : Name
  /-- Its C text. -/
  text : String
  /-- Which parameters it borrows. The memory that `Mem.set` changes must be its own. -/
  borrows : List Bool
  /-- Whether proofs know nothing of what it answers. -/
  isOpaque : Bool

/-- The three trusted or checked primitives. -/
def primitives : List Primitive :=
  [⟨``Cada.Core.Mem.get, "((uint64_t const *)#1)[#2]", [true, false, false], false⟩,
   ⟨``Cada.Core.Mem.set, "(((uint64_t *)#1)[#2] = #3, #1)", [false, false, false, false], false⟩,
   ⟨``Cada.Core.guess, "((uint64_t)__builtin_ctzg((uint64_t)#1, 64))", [false], true⟩]

/-- How definition `n` differs from primitive `p`, if it does. -/
def primitiveFault? (env : Environment) (n : Name) (p : Primitive) : Option String :=
  let known := match env.find? n with
    | some (.opaqueInfo _) => false
    | _ => true
  match findEnvDecl env n, getExternAttrData? env n with
  | some (.extern (xs := xs) ..), some data =>
    if data.entries != [.inline `c p.text] then some s!"{n} does not have the C text listed for {p.name}"
    else if xs.toList.map (·.borrow) != p.borrows then some s!"{n} does not borrow as listed for {p.name}"
    else if known == p.isOpaque then some s!"{n} should be opaque exactly if {p.name} is listed so"
    else none
  | _, _ => some s!"{n} is not a primitive"

/-- Whether other code runs in place of a definition. Lean does this itself only for what it
makes for a type. -/
def isSwapped (env : Environment) (n : Name) : Bool :=
  (Compiler.getImplementedBy? env n).isSome && !madeForType env n

/-- Stores something else. -/
@[extern c inline "(((uint64_t *)#1)[#2] = #3 + 1, #1)"]
def plantedText (m : Core.Mem) (i v : UInt64) (h : i.toNat < m.size) : Core.Mem := m.set i v h

/-- Changes memory that is not its own. -/
@[extern c inline "(((uint64_t *)#1)[#2] = #3, #1)"]
def plantedBorrow (m : @& Core.Mem) (i v : UInt64) (h : i.toNat < m.size) : Core.Mem := m.set i v h

/-- A guess that proofs believe to be 0. -/
@[extern c inline "((uint64_t)__builtin_ctzg((uint64_t)#1, 64))"]
def plantedKnown (_ : UInt64) : UInt64 := 0

/-- What runs in place of the next one. -/
def plantedOther (_ : UInt64) : UInt64 := 1

/-- Not what runs. -/
@[implemented_by plantedOther]
def plantedSwap (x : UInt64) : UInt64 := x

-- The audit refuses each planted function, so it can refuse.
run_cmd do
  let env ← getEnv
  let mut refused : Nat := 0
  for f in [``plantedCell, ``plantedShare, ``plantedPeek, ``plantedCount] do
    let some (.fdecl (body := b) ..) := findEnvDecl env f
      | throwError m!"{f} was not compiled"
    if (refusedIn wordOperations.contains b).isEmpty then
      throwError m!"the audit accepts {f}"
    refused := refused + 1
  for (f, name) in [(``plantedText, ``Core.Mem.set), (``plantedBorrow, ``Core.Mem.set),
      (``plantedKnown, ``Core.guess)] do
    let some p := primitives.find? (·.name == name) | throwError m!"{name} is not listed"
    if (primitiveFault? env f p).isNone then throwError m!"the audit takes {f} for {name}"
    refused := refused + 1
  unless isSwapped env ``plantedSwap do throwError m!"the audit accepts {``plantedSwap}"
  refused := refused + 1
  logInfo m!"compiled-core audit: {refused} planted functions refused"

run_cmd do
  let env ← getEnv
  let mut decls : Array Decl := #[]
  for h : i in [0:env.header.moduleNames.size] do
    if holdsCode env.header.moduleNames[i] then
      let (unread, read) := (compiledDecls env i).partition fun d =>
        isBoxedTwin d.name || isSplitter d.name
      decls := decls ++ read
      for d in unread do
        if isExport env d.name then throwError m!"{d.name} is exported but not read"
  let core : NameSet := decls.foldl (fun s d => s.insert d.name) {}
  let allowed := fun f : Name => core.contains f || wordOperations.contains f
  let mut violations : Array String := #[]
  let mut bodies : Nat := 0
  for d in decls do
    match d with
    | .fdecl (xs := xs) (body := b) .. =>
      bodies := bodies + 1
      if xs.isEmpty then
        violations := violations.push s!"{d.name} is a constant, set only by Lean's initialiser"
      for why in refusedIn allowed b do
        violations := violations.push s!"{d.name} {why}"
    | .extern (f := f) .. =>
      unless primitives.any (·.name == f) do
        violations := violations.push s!"{f} is an unknown primitive"
  for p in primitives do
    if let some why := primitiveFault? env p.name p then violations := violations.push why
  if bodies = 0 then
    violations := violations.push "no compiled core found: the audit read nothing"
  unless violations.isEmpty do
    throwError m!"compiled-core audit failed:\n{"\n".intercalate violations.toList}"
  logInfo m!"compiled-core audit: {bodies} functions, no allocation and no reference count"

-- What the proofs are about is what runs.
run_cmd do
  let env ← getEnv
  let mut violations : Array String := #[]
  let mut constants : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    unless laidOut.contains env.header.moduleNames[i].getRoot do continue
    for n in env.header.moduleData[i]!.constNames do
      constants := constants + 1
      if isSwapped env n then
        violations := violations.push s!"{n} has `implemented_by`: other code runs in its place"
  if constants = 0 then
    violations := violations.push "no declaration found: the audit read nothing"
  unless violations.isEmpty do
    throwError m!"swapped-code audit failed:\n{"\n".intercalate violations.toList}"
  logInfo m!"swapped-code audit: {constants} declarations, none with other code in its place"

/-- A function that `isWritten` must see. -/
def plantedPublic (x : Nat) : Nat := x + 1

/-- The same, with a name that Lean changes. -/
private def plantedPrivate (x : Nat) : Nat := x + 2

/-- A type, for which Lean makes functions of its own. -/
inductive PlantedType where
  /-- A constructor. -/
  | one
  /-- Another. -/
  | two (x : Nat)

-- Proofs hold no code: nothing written in a `Refinement` or `Theorems` module is compiled.
run_cmd do
  let env ← getEnv
  for f in [``plantedPublic, ``plantedPrivate] do
    unless ← liftCoreM (isWritten env f) do throwError m!"the audit misses {f}"
  for f in [``PlantedType.ctorIdx, ``PlantedType.ctorElim, ``PlantedType.two.elim] do
    if ← liftCoreM (isWritten env f) then throwError m!"the audit takes {f} for written code"
  let mut violations : Array String := #[]
  let mut modules : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]
    unless [some .refinement, some .theorems].contains (moduleRole? name) do continue
    modules := modules + 1
    for d in compiledDecls env i do
      if ← liftCoreM (isWritten env d.name) then
        violations := violations.push s!"{d.name} in {name} is compiled: make it noncomputable"
  if modules = 0 then
    violations := violations.push "no proof module found: the audit read nothing"
  unless violations.isEmpty do
    throwError m!"compiled-proof audit failed:\n{"\n".intercalate violations.toList}"
  logInfo m!"compiled-proof audit: {modules} modules hold no code"

end CadaAudit
