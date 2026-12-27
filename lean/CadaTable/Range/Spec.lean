-- SPDX-License-Identifier: MIT
/-!
# Byte ranges

For the slab layout lemmas of the size-class table. The fields are literal `Nat`, because
`omega` does not see through type aliases.
-/

namespace CadaTable

/-- A half-open byte range `[base, base + len)`. `base` is a byte address, `len`
a byte count. -/
structure Range where
  base : Nat
  len : Nat
  deriving Repr, DecidableEq

namespace Range

/-- One past the last byte of the range. -/
def stop (r : Range) : Nat := r.base + r.len

/-- Two ranges are disjoint when one ends at or before the other begins. -/
def Disjoint (a b : Range) : Prop := a.stop ≤ b.base ∨ b.stop ≤ a.base

instance (a b : Range) : Decidable (Disjoint a b) := by unfold Disjoint stop; infer_instance

end Range

end CadaTable
