-- SPDX-License-Identifier: MIT
import CadaTable.SizeClass.Impl.Table
import CadaTable.SizeClass.Spec

/-!
# Size classes: the checks that run on the generated table

`lake exe check` evaluates each of these, and CI runs it. The table is too large for the
kernel to reduce, so the theorems about it take the results as hypotheses.
-/

namespace CadaTable

open CadaTable.Generated

/-- Granule `g` is sound when the lookup class covers the whole granule: its size is at
least the granule's largest request `(g+1)·quantum`. -/
def granuleOk (g : Nat) : Bool :=
  match sizeToClass[g]? with
  | some ci => match sizeClasses[ci]? with
    | some row => decide ((g + 1) * quantum ≤ row.size)
    | none => false
  | none => false

/-- The whole emitted lookup is sound: every granule up to `small_max` is covered. This
Bool is *evaluated* by `lake exe check`; it is not `decide`-reduced in the kernel. -/
def coversAllB : Bool := (List.range (smallMax / quantum)).all granuleOk

/-- The emitted table satisfies the §9.4 per-range spacing policy. Like `coversAllB`, this
Bool is *evaluated* by `lake exe check` (the products would strain in-kernel `decide`). -/
def spacingOkB : Bool := spacingOk sizeClasses

/-- The generated `maxAlign` equals the widest class alignment. A runtime can reject an
over-aligned request in O(1) when `align > maxAlign`; that is sound only if `maxAlign` is the
true maximum, so the `lake exe check` gate re-derives it from the emitted rows (DD-1). -/
def maxAlignOkB : Bool := maxAlign == maxAlignOf sizeClasses

/-- The generated `hugeThreshold` (medium/large boundary, §9.2/§A.1) is well-formed: strictly
above the small path and a whole number of allocator pages, so the medium range is non-empty
and a page-rounded medium request can never reach the large regime. -/
def hugeThresholdOkB : Bool :=
  decide (smallMax < hugeThreshold) && decide (hugeThreshold % pageSize = 0)

/-- Granule `g`'s lookup is *minimal*, not merely covering: the class before the chosen one is
too small for the granule's smallest request `g*quantum + 1`, so no smaller class fits. With
`coversAllB` (coverage) this pins the emitted lookup to the unique smallest-fitting class. -/
def granuleMinimalB (g : Nat) : Bool :=
  match sizeToClass[g]? with
  | none => false
  | some 0 => true
  | some (p + 1) =>
    match sizeClasses[p]? with
    | none => false
    | some prev => decide (prev.size < g * quantum + 1)

/-- The whole emitted lookup is minimal: every granule up to `small_max` maps to the smallest
fitting class. Evaluated by `lake exe check`, like `coversAllB`. -/
def minimalLookupB : Bool := (List.range (smallMax / quantum)).all granuleMinimalB

/-- The model's *own* lookup, computed from the row sizes alone (not read off the emitted
table): the first class index whose size covers `req`. -/
def firstFitIdx (req : Nat) : Option Nat :=
  (List.range sizeClasses.length).find? (fun i =>
    match sizeClasses[i]? with
    | some r => Nat.ble req r.size
    | none => false)

/-- **Model-vs-emitted lookup differential (DD-1).** For every granule the *emitted*
`sizeToClass` entry equals the index the model independently computes from the class sizes
(`firstFitIdx` of the granule's smallest request). This is a genuine cross-source check — the
emitted table provably *is* the model's lookup, not merely "both came from one generator".
Evaluated by `lake exe check`. -/
def lookupMatchesModelB : Bool :=
  (List.range (smallMax / quantum)).all (fun g =>
    sizeToClass[g]? == firstFitIdx (g * quantum + 1))

end CadaTable
