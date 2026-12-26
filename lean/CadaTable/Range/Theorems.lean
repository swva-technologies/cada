-- SPDX-License-Identifier: MIT
import CadaTable.Range.Spec

/-!
# Byte ranges: theorems
-/

namespace CadaTable

namespace Range

/-- Two adjacent ranges sharing a cut point are disjoint. -/
theorem disjoint_of_adjacent {a b : Range} (h : a.stop ≤ b.base) : Disjoint a b :=
  Or.inl h

end Range

end CadaTable
