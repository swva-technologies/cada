-- SPDX-License-Identifier: MIT
import Cada.Memory.Impl

/-!
# The load and the store, each alone

Nothing proves that the C text of `Mem.get` and `Mem.set` is a load and a store. So the
build of `crates/cada-image` for the cores' target compiles each function here alone, from
the C that Lean makes, and compares its machine code with the expected instruction. The
planted function must differ.
-/

namespace CadaAudit

open Cada.Core

/-- One load. -/
def loadAlone (m : @& Mem) (i : UInt64) (h : i.toNat < m.size) : UInt64 := m.get i h

/-- One store. -/
def storeAlone (m : Mem) (i v : UInt64) (h : i.toNat < m.size) : Mem := m.set i v h

/-- A load and more. -/
def plantedLoad (m : @& Mem) (i : UInt64) (h : i.toNat < m.size) : UInt64 := m.get i h + 1

end CadaAudit
