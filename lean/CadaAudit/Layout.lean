-- SPDX-License-Identifier: MIT
import Lean

/-!
# Where a declaration lives

In `Cada` and in `CadaTable`, a *unit* is one directory for each thing that is specified. It holds up to four files:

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

/-- The libraries that are laid out in units. -/
def laidOut : List Name := [`Cada, `CadaTable]

/-- The role of `<library>.<unit>.<role>` or `<library>.<unit>.<role>.<part>`. A unit may be inside
another, as `Pool.Ticket` is. `none` for a module outside the layout. -/
def moduleRole? (n : Name) : Option Role :=
  match n.components.span (roleOf? · |>.isNone) with
  | (library :: _ :: _, r :: part) =>
    if laidOut.contains library && part.length ≤ 1 && part.all (roleOf? · |>.isNone) then roleOf? r else none
  | _ => none

/-- Which roles a file may import. Nothing but `Theorems` imports `Theorems`, so no
compiled code waits for a proof that it does not need. -/
def Role.mayImport : Role → Role → Bool
  | .spec, r => r = .spec
  | .theorems, _ => true
  | _, r => r ≠ .theorems

/-- Whether a module may hold the code of a core. -/
def holdsCode (n : Name) : Bool := n.getRoot == `Cada && moduleRole? n = some .impl

end CadaAudit
