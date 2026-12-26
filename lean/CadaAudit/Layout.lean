-- SPDX-License-Identifier: MIT
import Lean

/-!
# Where a declaration of `Cada` lives

A *unit* is one directory for each thing that is specified. It holds up to four files:

* `Spec`: types, definitions and the predicates that theorems are about.
* `Impl`: the code that runs, and the proofs and memory layouts that it carries.
* `Refinement`: that `Impl` does what `Spec` says.
* `Theorems`: everything else that is proved.

A long file is a directory of the same name, and the plain file beside it only imports
the parts. `Audit.lean` holds the modules to this, and `Compiled.lean` the compiled code.
-/

namespace CadaAudit

open Lean

/-- What a file of a unit holds. -/
inductive Role where
  /-- What is meant. -/
  | spec
  /-- What runs. -/
  | impl
  /-- That what runs does what is meant. -/
  | refinement
  /-- What else is proved. -/
  | theorems
  deriving DecidableEq

/-- The role a file's name gives it. -/
def roleOf? : Name → Option Role
  | `Spec => some .spec
  | `Impl => some .impl
  | `Refinement => some .refinement
  | `Theorems => some .theorems
  | _ => none

/-- The role of `Cada.<unit>.<role>` or `Cada.<unit>.<role>.<part>`. A unit may be inside
another, as `Pool.Ticket` is. `none` for a module outside the layout. -/
def moduleRole? (n : Name) : Option Role :=
  match n.components.span (roleOf? · |>.isNone) with
  | (`Cada :: _ :: _, r :: part) =>
    if part.length ≤ 1 && part.all (roleOf? · |>.isNone) then roleOf? r else none
  | _ => none

/-- Which roles a file may import. Nothing but `Theorems` imports `Theorems`, so no
compiled code waits for a proof that it does not need. -/
def Role.mayImport : Role → Role → Bool
  | .spec, r => r = .spec
  | .theorems, _ => true
  | _, r => r ≠ .theorems

/-- The modules that are not in units yet, in the directories they had before. The list
only gets shorter: the audit refuses an entry whose module is gone. -/
def unmoved : List Name := [
  `Cada.Core.BlockTree, `Cada.Core.Heap, `Cada.Core.HeapAlloc, `Cada.Core.HeapFind,
  `Cada.Core.HeapFree, `Cada.Core.HeapLists, `Cada.Core.HeapLocate, `Cada.Core.HeapMark,
  `Cada.Core.HeapReserve, `Cada.Core.HeapSlab, `Cada.Core.HeapStart, `Cada.Core.HeapState,
  `Cada.Core.HeapTake, `Cada.Core.HeapWords, `Cada.Core.Links, `Cada.Core.NodeWord,
  `Cada.Core.SlotBits, `Cada.Core.TreeCarve, `Cada.Core.TreeCheapest, `Cada.Core.TreeEdit,
  `Cada.Core.TreeFits, `Cada.Core.TreeMerge, `Cada.Core.TreePlace, `Cada.Core.TreePlan,
  `Cada.Core.TreeRebuild, `Cada.Core.TreeShape, `Cada.Core.TreeSplits, `Cada.Core.TreeStart,
  `Cada.Core.TreeStep, `Cada.Core.TreeTake, `Cada.Core.TreeWalk, `Cada.Refinement.BlockTree,
  `Cada.Refinement.Carve, `Cada.Refinement.Cheapest, `Cada.Refinement.Division,
  `Cada.Refinement.Heap, `Cada.Refinement.Rebuild, `Cada.Spec.BlockTree, `Cada.Spec.Cheapest,
  `Cada.Spec.Heap, `Cada.Spec.Rebuild, `Cada.Theorems.Admission, `Cada.Theorems.BlockTree,
  `Cada.Theorems.Cheapest, `Cada.Theorems.Division, `Cada.Theorems.Heap,
  `Cada.Theorems.Placement, `Cada.Theorems.Rebuild, `Cada.Theorems.Tree]

/-- The role of a module that has not moved, by its directory. -/
def unmovedRole? (n : Name) : Option Role :=
  if !unmoved.contains n then none
  else match n.components with
    | [`Cada, `Core, _] => some .impl
    | [`Cada, d, _] => roleOf? d
    | _ => none

/-- Whether a module may hold code that runs. -/
def holdsCode (n : Name) : Bool := moduleRole? n = some .impl || unmovedRole? n = some .impl

end CadaAudit
