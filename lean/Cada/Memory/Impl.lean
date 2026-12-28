-- SPDX-License-Identifier: MIT

/-!
# Memory the caller supplies

A core keeps its state in 64-bit words that belong to its caller. In the model
that memory is an array. In the compiled code it is a bare `uint64_t *` with no
header in front of it, and `Mem.get` and `Mem.set` are one load and one store.

These two `extern` definitions are trusted: nothing proves that the C text does
what the Lean definition beside it says. `CadaAudit/Compiled.lean` holds the text as it
is, and the build of `crates/cada-image` checks that each, compiled alone for the target,
is one load or one store. Two facts make them right.

* **Bounds.** Both take a proof that the index is inside the memory, so an
  access outside it does not elaborate.
* **One owner.** A store in place is right only if nothing else still uses the
  old contents. Lean's compiler shares a value by calling its reference counter,
  whose cold path is in Lean's runtime. A core is linked with no runtime, so one
  that shares its memory does not link.

Compiled code must not look inside a `Mem` in any other way. The audit refuses a
core whose compiled form calls anything but these two, machine-word arithmetic
and other core functions.
-/

namespace Cada.Core

/-- The words a core works on. -/
structure Mem where
  /-- Their contents, in the model only. -/
  words : Array UInt64

namespace Mem

/-- How many words there are. -/
noncomputable def size (m : Mem) : Nat := m.words.size

/-- Loads word `i`. -/
@[extern c inline "((uint64_t const *)#1)[#2]"]
def get (m : @& Mem) (i : UInt64) (h : i.toNat < m.size) : UInt64 := m.words[i.toNat]'h

/-- Stores `v` at word `i`. -/
@[extern c inline "(((uint64_t *)#1)[#2] = #3, #1)"]
def set (m : Mem) (i v : UInt64) (h : i.toNat < m.size) : Mem := ⟨m.words.set i.toNat v h⟩

end Mem

end Cada.Core
