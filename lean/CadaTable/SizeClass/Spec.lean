-- SPDX-License-Identifier: MIT
import CadaTable.Range.Spec

/-!
# Size classes: what a table is, and when it is sound

* `SizeClassRow` is one class, and `tableOk` says when a table of them is well-formed.
* `Params` and `buildTable` give a uniform table, which is a function of its parameters.
  The general theorems are about it. It is not the generated table.
* `sizeClassOf` models the lookup from a size and an alignment to a class.
* `spacingStep` bounds the ratio between two neighbouring classes.
-/

namespace CadaTable

/-- One size class. Field names match the generated table. -/
structure SizeClassRow where
  size : Nat
  align : Nat
  slabPages : Nat
  objectsPerSlab : Nat
  batch : Nat
  maxLocalCapacity : Nat
  deriving Repr, DecidableEq

/-- A natural number is a power of two. -/
def isPow2 (n : Nat) : Bool :=
  n != 0 && Nat.land n (n - 1) == 0

/-- Per-row invariants (§9.3 alignment, §9.5 slab layout and batch bounds). -/
def rowOk (pageSize quantum : Nat) (r : SizeClassRow) : Bool :=
  r.size != 0
    && r.align != 0
    && isPow2 r.align
    && r.size % r.align == 0          -- §9.3 third constraint (load-bearing)
    && r.size % quantum == 0          -- granule-lookup soundness
    && Nat.ble r.align r.size         -- align ≤ size
    && r.slabPages != 0               -- ≥ 1
    && r.objectsPerSlab != 0          -- ≥ 1
    && r.objectsPerSlab == r.slabPages * pageSize / r.size   -- exact packing
    && Nat.ble (r.objectsPerSlab * r.size) (r.slabPages * pageSize)  -- fits the span
    && r.batch != 0                   -- ≥ 1
    && Nat.ble r.batch r.maxLocalCapacity   -- §9.5 batch ≤ capacity

/-- Sizes are strictly increasing. (Bool-valued comparisons so the predicate is
decidable by evaluation; `Nat.blt`/`Nat.ble` return `Bool`, unlike `<`/`≤`.) -/
def monotone : List SizeClassRow → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a.size b.size && monotone (b :: rest)

/-- §9.4 per-range geometric spacing, as a `Bool` on an adjacent pair `(a, b)`: tiny
classes (≤ 48 B) are alignment-dominated (ratio ≤ 2/1); above that the ratio tightens to
4/3 (≤ 128 B), 6/5 (≤ 1024 B), and 9/8 (larger). Mirrors the size-class generator's §9.4
policy check (`tools/size-class-gen/src/model.rs`), so the Lean side re-verifies the
*shipped* table — not only the parameterized one. -/
def spacingStepB (a b : SizeClassRow) : Bool :=
  if b.size ≤ 48 then Nat.ble b.size (2 * a.size)
  else if b.size ≤ 128 then Nat.ble (b.size * 3) (4 * a.size)
  else if b.size ≤ 1024 then Nat.ble (b.size * 5) (6 * a.size)
  else Nat.ble (b.size * 8) (9 * a.size)

/-- §9.4 spacing over a whole table: every adjacent pair is within range ratio. Bool-valued
(decidable by evaluation), like `monotone`. -/
def spacingOk : List SizeClassRow → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => spacingStepB a b && spacingOk (b :: rest)

/-- Whole-table well-formedness: non-empty, every row sound, strictly
increasing, and the largest class equals `smallMax` (coverage upper bound). -/
def tableOk (pageSize quantum smallMax : Nat) (rows : List SizeClassRow) : Bool :=
  !rows.isEmpty
    && rows.all (rowOk pageSize quantum)
    && monotone rows
    && (match rows.getLast? with
        | some last => last.size == smallMax
        | none => false)

/-! ## A table built from its parameters -/

/-- The build constants the table derives from (§9.4 / Appendix C). -/
structure Params where
  /-- Allocator page size in bytes. -/
  page : Nat
  /-- Alignment quantum (minimum class spacing), a power of two. -/
  quantum : Nat
  /-- Smallest class size (`= quantum`). -/
  tinyMin : Nat
  /-- Largest small-path request the table serves. -/
  smallMax : Nat
  /-- Middle→front transfer batch. -/
  batch : Nat
  /-- Per-CPU hard capacity (`batch ≤ cap`). -/
  cap : Nat
  deriving Repr, DecidableEq

/-- The build constants are internally consistent. Every W1-4 obligation takes
this as its hypothesis, so nothing below is proved for a degenerate table.
`@[reducible]` so the concrete generated parameters can be checked by `decide`. -/
@[reducible] def Params.Valid (p : Params) : Prop :=
  0 < p.page ∧ 0 < p.quantum ∧ isPow2 p.quantum = true ∧ p.quantum ∣ p.smallMax ∧
    p.tinyMin = p.quantum ∧ 0 < p.smallMax ∧ p.smallMax ≤ p.page ∧
    0 < p.batch ∧ p.batch ≤ p.cap

/-- Class `k` (1-based): `k` quanta wide, quantum-aligned, exact-packed into one
page. The objects-per-slab count is computed (`floor(page / size)`), never
written by hand. -/
def buildRow (p : Params) (k : Nat) : SizeClassRow :=
  { size := k * p.quantum
    align := p.quantum
    slabPages := 1
    objectsPerSlab := p.page / (k * p.quantum)
    batch := p.batch
    maxLocalCapacity := p.cap }

/-- The whole table: classes `1·quantum, 2·quantum, …, smallMax`. A pure function
of `p` — the W1-4a deliverable. -/
def buildTable (p : Params) : List SizeClassRow :=
  (List.range' 1 (p.smallMax / p.quantum)).map (buildRow p)

/-! ## Where alignment decides -/

/-- The class size a request rounds up to under quantum spacing: the smallest
multiple of `quantum` that is `≥ req`. -/
def roundedSize (quantum req : Nat) : Nat := ((req - 1) / quantum + 1) * quantum

/-! ## The layout of a slab -/

/-- The byte range of object `i` in a slab based at `base` with stride `size`. -/
def slabSlot (base size i : Nat) : Range := ⟨base + i * size, size⟩

/-! ## Finding the class of a request -/

/-- The (0-based) class index a small request maps to under quantum spacing. -/
def uniformClassOf (p : Params) (req : Nat) : Nat := (req - 1) / p.quantum

/-! ## Requests that need more alignment -/

/-- Class `i` exists and is naturally aligned enough for `align` (the walk's
per-index predicate). -/
def alignSatAt (classes : List SizeClassRow) (align i : Nat) : Bool :=
  match classes[i]? with
  | some r => Nat.ble align r.align
  | none => false

/-- Mirror of the runtime `align_walk`: the first class index `≥ start` that is
naturally aligned enough for `align`, or `none`. The over-alignment escape
(§9.3/§25.5) advances to a sufficiently-aligned class — it never offset-adjusts an
object inside a shared slab. -/
def alignWalk (classes : List SizeClassRow) (start align : Nat) : Option Nat :=
  (List.range classes.length).find? (fun i => Nat.ble start i && alignSatAt classes align i)

/-- The size→class mapping, modeled: granule-lookup then the over-alignment walk
(mirrors the runtime `size_class_in`). -/
def sizeClassOf (classes : List SizeClassRow) (sizeToClass : List Nat)
    (quantum size align : Nat) : Option Nat :=
  match sizeToClass[(size - 1) / quantum]? with
  | some start => alignWalk classes start align
  | none => none

/-! ## The largest alignment -/

/-- The maximum alignment over a class list. -/
def maxAlignOf (classes : List SizeClassRow) : Nat :=
  classes.foldl (fun acc r => max acc r.align) 0

/-! ## Spacing in the generated table -/

/-- Every adjacent pair of a list satisfies `R` — a self-contained `List.Chain'` (this
project is Mathlib-free). -/
def Adjacent {α : Type _} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => R a b ∧ Adjacent R (b :: rest)

/-- The §9.4 spacing relation as a `Prop` on an adjacent class pair, matching `spacingStepB`. -/
def spacingStep (a b : SizeClassRow) : Prop :=
  if b.size ≤ 48 then b.size ≤ 2 * a.size
  else if b.size ≤ 128 then b.size * 3 ≤ 4 * a.size
  else if b.size ≤ 1024 then b.size * 5 ≤ 6 * a.size
  else b.size * 8 ≤ 9 * a.size

end CadaTable
