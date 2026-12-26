-- SPDX-License-Identifier: MIT
import CadaTable.Range.Theorems
import CadaTable.SizeClass.Impl.Checks

/-!
# Size classes: theorems

* For the uniform table, with any valid parameters: the spacing and waste bounds, the slab
  layout, and `buildTable_covers`.
* For the generated table, from the checks that `lake exe check` evaluates:
  `size_class_table_covers_all_small_requests`, `size_class_lookup_minimal` and
  `generated_table_spacing`. No theorem uses `native_decide`.
-/

namespace CadaTable

open CadaTable.Generated

/-! ## A table built from its parameters -/

@[simp] theorem buildTable_length (p : Params) :
    (buildTable p).length = p.smallMax / p.quantum := by
  simp [buildTable, List.length_range']

/-- The `i`-th row of the table is class `i+1`. -/
theorem buildTable_get? (p : Params) (i : Nat) (h : i < p.smallMax / p.quantum) :
    (buildTable p)[i]? = some (buildRow p (i + 1)) := by
  have hk : (1 : Nat) + 1 * i = i + 1 := by omega
  simp only [buildTable, List.getElem?_map, List.getElem?_range' h, Option.map_some, hk]

@[simp] theorem buildRow_size (p : Params) (k : Nat) : (buildRow p k).size = k * p.quantum := rfl
@[simp] theorem buildRow_align (p : Params) (k : Nat) : (buildRow p k).align = p.quantum := rfl

/-! ## Where spacing decides -/

/-- **Spacing-dominated bound (§9.4).** For quantum-spaced classes (each class is
one quantum wider than the previous), once the previous class is at least `Wden`
quanta wide — i.e. we are out of the alignment-dominated regime — the spacing
ratio `r(c) = size(c)/size(prev)` is bounded by `1 + 1/Wden`. Stated as the
integer cross-multiplied inequality so it needs no rationals:
`size(c) · Wden ≤ (Wden + 1) · size(prev)`. With `Wden = 3` this is the SPEC's
`r ≤ 1.33` target for the 49–128 B range; `Wden = 5` gives `1.20`, `8` gives
`1.125`. -/
theorem spacing_dominated_bound (sizePrev sizeC quantum Wden : Nat)
    (hspace : sizeC = sizePrev + quantum) (hregime : quantum * Wden ≤ sizePrev) :
    sizeC * Wden ≤ (Wden + 1) * sizePrev := by
  have hL : sizeC * Wden = sizePrev * Wden + quantum * Wden := by rw [hspace, Nat.add_mul]
  have hR : (Wden + 1) * sizePrev = sizePrev * Wden + sizePrev := by
    rw [Nat.add_one_mul, Nat.mul_comm]
  omega

/-- The uniform table is exactly quantum-spaced: adjacent class sizes differ by
one quantum. This is the hypothesis `spacing_dominated_bound` consumes. -/
theorem buildRow_quantum_spaced (p : Params) (k : Nat) :
    (buildRow p (k + 1)).size = (buildRow p k).size + p.quantum := by
  simp only [buildRow_size]; rw [Nat.add_one_mul]

/-! ## Where alignment decides -/

/-- The rounded size never under-serves the request (§9.5 "mapped class size is
at least requested size"). -/
theorem roundedSize_ge (quantum req : Nat) (hq : 0 < quantum) (h1 : 1 ≤ req) :
    req ≤ roundedSize quantum req := by
  unfold roundedSize
  have hdm := Nat.div_add_mod (req - 1) quantum
  have hlt := Nat.mod_lt (req - 1) hq
  have hexp : ((req - 1) / quantum + 1) * quantum
      = quantum * ((req - 1) / quantum) + quantum := by
    rw [Nat.add_one_mul, Nat.mul_comm]
  omega

/-- **Alignment-dominated waste caveat (§9.4).** Below `q/W` a flat per-request
waste target is unattainable; instead waste is bounded by the quantum. The
absolute waste of rounding a request to the next quantum multiple is strictly
less than one quantum, i.e. `waste_ratio(req) ≤ (q-1)/req`. -/
theorem alignment_dominated_waste (quantum req : Nat) (hq : 0 < quantum) (h1 : 1 ≤ req) :
    roundedSize quantum req - req < quantum := by
  unfold roundedSize
  have hdm := Nat.div_add_mod (req - 1) quantum
  have hlt := Nat.mod_lt (req - 1) hq
  have hexp : ((req - 1) / quantum + 1) * quantum
      = quantum * ((req - 1) / quantum) + quantum := by
    rw [Nat.add_one_mul, Nat.mul_comm]
  omega

/-- Minimality of the rounding: the *previous* quantum multiple is below the
request, so `roundedSize` is the smallest class that fits (§9.5). -/
theorem roundedSize_pred_lt (quantum req : Nat) (hq : 0 < quantum) (h1 : 1 ≤ req) :
    ((req - 1) / quantum) * quantum < req := by
  have hdm := Nat.div_add_mod (req - 1) quantum
  have hlt := Nat.mod_lt (req - 1) hq
  have hexp : ((req - 1) / quantum) * quantum = quantum * ((req - 1) / quantum) :=
    Nat.mul_comm _ _
  omega

/-! ## The layout of a slab -/

/-- §9.3 third constraint: `size(c)` is an integer multiple of `align(c)`. Under
quantum spacing `align = quantum` and `size = k·quantum`, so divisibility holds
for every class. This is the proof obligation behind "alignment is sufficient". -/
theorem buildRow_align_dvd_size (p : Params) (k : Nat) :
    (buildRow p k).align ∣ (buildRow p k).size := by
  simp only [buildRow_size, buildRow_align]
  exact ⟨k, by rw [Nat.mul_comm]⟩

/-- §9.5 slab layout: the carved objects fit within the slab without overflowing
the span. `objectsPerSlab = floor(slabBytes / size)`, so `objects · size ≤
slabBytes` by the division bound. -/
theorem buildRow_objects_fit (p : Params) (k : Nat) :
    (buildRow p k).objectsPerSlab * (buildRow p k).size ≤ (buildRow p k).slabPages * p.page := by
  simp only [buildRow, Nat.one_mul]
  exact Nat.div_mul_le_self _ _

/-- Distinct slab slots are disjoint (§9.5 "object ranges in a slab are pairwise
disjoint"): consecutive objects are laid at `base + i·size`, so slot `i` ends
exactly where slot `i+1` begins. -/
theorem slabSlot_disjoint_of_lt (base size i j : Nat) (hlt : i < j) :
    Range.Disjoint (slabSlot base size i) (slabSlot base size j) := by
  apply Range.disjoint_of_adjacent
  simp only [slabSlot, Range.stop]
  have : (i + 1) * size ≤ j * size := Nat.mul_le_mul_right size hlt
  rw [Nat.add_one_mul] at this
  omega

/-- The full list of slab slots is pairwise disjoint. -/
theorem slabSlots_pairwise_disjoint (base size n : Nat) :
    (((List.range n).map (slabSlot base size))).Pairwise Range.Disjoint := by
  apply List.Pairwise.map
  · intro a b hab
    exact slabSlot_disjoint_of_lt base size a b hab
  · exact List.pairwise_lt_range

/-! ## Finding the class of a request -/

/-- For a divisor that divides `n`, dropping one byte drops the quotient: this is
exactly what makes the top class `smallMax` cover `smallMax` and no request spill
past the table. -/
theorem pred_div_lt_of_dvd {q n : Nat} (hdvd : q ∣ n) (hn : 0 < n) :
    (n - 1) / q < n / q := by
  have hm : q * (n / q) = n := Nat.mul_div_cancel' hdvd
  have hle : (n - 1) / q * q ≤ n - 1 := Nat.div_mul_le_self (n - 1) q
  have hlt : q * ((n - 1) / q) < q * (n / q) := by
    rw [Nat.mul_comm q ((n - 1) / q), hm]; omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- The chosen index is in bounds (lookup totality, §9.5). -/
theorem uniformClassOf_lt_length (p : Params) (hp : p.Valid) (req : Nat)
    (h1 : 1 ≤ req) (h2 : req ≤ p.smallMax) :
    uniformClassOf p req < (buildTable p).length := by
  have hq : 0 < p.quantum := hp.2.1
  have hdvd : p.quantum ∣ p.smallMax := hp.2.2.2.1
  rw [buildTable_length]
  unfold uniformClassOf
  have hle : (req - 1) / p.quantum ≤ (p.smallMax - 1) / p.quantum :=
    Nat.div_le_div_right (by omega)
  have hpred : (p.smallMax - 1) / p.quantum < p.smallMax / p.quantum :=
    pred_div_lt_of_dvd hdvd (by omega)
  omega

/-- **`size_class_table_covers_all_small_requests` (§33.4), general form.** Every
request `1 ≤ req ≤ smallMax` maps to an in-bounds class whose size is at least
the request (sufficient) and is the smallest such class (minimal): the previous
class is too small. For the generated tuned table it is
`size_class_table_covers_all_small_requests`, below. -/
theorem buildTable_covers (p : Params) (hp : p.Valid) (req : Nat)
    (h1 : 1 ≤ req) (h2 : req ≤ p.smallMax) :
    ∃ row, (buildTable p)[uniformClassOf p req]? = some row ∧
      req ≤ row.size ∧
      (∀ j, j < uniformClassOf p req → ∀ rowj, (buildTable p)[j]? = some rowj → rowj.size < req) := by
  have hq : 0 < p.quantum := hp.2.1
  have hidx : uniformClassOf p req < (buildTable p).length :=
    uniformClassOf_lt_length p hp req h1 h2
  rw [buildTable_length] at hidx
  refine ⟨buildRow p (uniformClassOf p req + 1), ?_, ?_, ?_⟩
  · exact buildTable_get? p _ hidx
  · -- sufficiency: size = roundedSize ≥ req
    have hsuf := roundedSize_ge p.quantum req hq h1
    simpa [buildRow_size, uniformClassOf, roundedSize] using hsuf
  · -- minimality: every earlier class is below req
    intro j hj rowj hrowj
    have hjlt : j < p.smallMax / p.quantum := Nat.lt_trans hj hidx
    rw [buildTable_get? p j hjlt] at hrowj
    injection hrowj with hrowj'
    subst hrowj'
    simp only [buildRow_size]
    -- (j+1)·quantum ≤ uniformClassOf·quantum = ((req-1)/quantum)·quantum < req
    have hj' : j + 1 ≤ uniformClassOf p req := hj
    have hle : (j + 1) * p.quantum ≤ uniformClassOf p req * p.quantum :=
      Nat.mul_le_mul_right p.quantum hj'
    have hmin := roundedSize_pred_lt p.quantum req hq h1
    unfold uniformClassOf at hle
    omega

/-! ## Requests that need more alignment -/

/-- **Over-alignment sufficiency (W2-3b).** Whatever class `alignWalk` selects is
at or after `start` and is naturally aligned enough for the request — so the
request is served without widening any slab's stride (the load-bearing §9.3/§25.5
rule, proved rather than only tested). -/
theorem alignWalk_sufficient {classes : List SizeClassRow} {start align ci : Nat}
    (h : alignWalk classes start align = some ci) :
    start ≤ ci ∧ ∃ r, classes[ci]? = some r ∧ align ≤ r.align := by
  unfold alignWalk at h
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true] at hpred
  obtain ⟨hstart, hsat⟩ := hpred
  refine ⟨Nat.le_of_ble_eq_true hstart, ?_⟩
  unfold alignSatAt at hsat
  split at hsat
  · next r hr => exact ⟨r, hr, Nat.le_of_ble_eq_true hsat⟩
  · next => simp at hsat

/-- End-to-end: the classified size class is naturally aligned enough for the
request — the W2-3b guarantee on the full modeled lookup. -/
theorem sizeClassOf_sufficient {classes : List SizeClassRow} {sizeToClass : List Nat}
    {quantum size align ci : Nat}
    (h : sizeClassOf classes sizeToClass quantum size align = some ci) :
    ∃ r, classes[ci]? = some r ∧ align ≤ r.align := by
  unfold sizeClassOf at h
  split at h
  · next start _ => exact (alignWalk_sufficient h).2
  · next => simp at h

/-! ## The largest alignment -/

theorem foldl_maxAlign_ge_init (l : List SizeClassRow) (init : Nat) :
    init ≤ l.foldl (fun acc r => max acc r.align) init := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init hd.align) (ih (max init hd.align))

theorem mem_align_le_foldl (l : List SizeClassRow) (init : Nat) {r : SizeClassRow}
    (hr : r ∈ l) : r.align ≤ l.foldl (fun acc r => max acc r.align) init := by
  induction l generalizing init with
  | nil => simp at hr
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init r.align)
        (foldl_maxAlign_ge_init tl (max init r.align))
    · exact ih (max init hd.align) hmem

/-- Every class's alignment is bounded by `maxAlignOf` — the fact behind the
runtime `align > MAX_ALIGN` fast-reject being sound. -/
theorem mem_align_le_maxAlignOf {classes : List SizeClassRow} {r : SizeClassRow}
    (hr : r ∈ classes) : r.align ≤ maxAlignOf classes :=
  mem_align_le_foldl classes 0 hr

/-- A sound granule yields its covering class and row. -/
theorem granuleOk_elim {g : Nat} (h : granuleOk g = true) :
    ∃ ci row, sizeToClass[g]? = some ci ∧ sizeClasses[ci]? = some row ∧
      (g + 1) * quantum ≤ row.size := by
  unfold granuleOk at h
  split at h
  · next ci hc =>
    split at h
    · next row hr => exact ⟨ci, row, hc, hr, by simpa using h⟩
    · next => simp at h
  · next => simp at h

/-- **`size_class_table_covers_all_small_requests` (§33.4).** Given the emitted lookup is
sound (`coversAllB = true`, verified by the `lean` CI gate), every request size up to
`small_max` maps through the lookup to a class whose size is at least the request. -/
theorem size_class_table_covers_all_small_requests (hcov : coversAllB = true)
    (req : Nat) (h1 : 1 ≤ req) (h2 : req ≤ smallMax) :
    ∃ ci row, sizeToClass[(req - 1) / quantum]? = some ci ∧
      sizeClasses[ci]? = some row ∧ req ≤ row.size := by
  have hq : 0 < quantum := by decide
  have hdvd : quantum ∣ smallMax := by decide
  -- the granule index is in range
  have hg : (req - 1) / quantum < smallMax / quantum := by
    have hle : (req - 1) / quantum ≤ (smallMax - 1) / quantum :=
      Nat.div_le_div_right (by omega)
    have hpred := pred_div_lt_of_dvd hdvd (show 0 < smallMax by decide)
    omega
  -- the granule is sound
  have hgok : granuleOk ((req - 1) / quantum) = true := by
    rw [coversAllB, List.all_eq_true] at hcov
    exact hcov _ (List.mem_range.mpr hg)
  obtain ⟨ci, row, hlut, hrow, hsize⟩ := granuleOk_elim hgok
  refine ⟨ci, row, hlut, hrow, ?_⟩
  -- req ≤ (g+1)·quantum ≤ row.size
  have hdm := Nat.div_add_mod (req - 1) quantum
  have hlt := Nat.mod_lt (req - 1) hq
  have hexp : ((req - 1) / quantum + 1) * quantum
      = quantum * ((req - 1) / quantum) + quantum := by
    rw [Nat.add_one_mul, Nat.mul_comm]
  omega

/-! ## The generated table -/

/-- From a minimal granule plus the chosen class's predecessor, the predecessor is
strictly below the granule's smallest request. -/
theorem granuleMinimalB_elim {g p : Nat} {prev : SizeClassRow} (ci : Nat)
    (h : granuleMinimalB g = true)
    (hlut : sizeToClass[g]? = some ci) (hci : ci = p + 1)
    (hprev : sizeClasses[p]? = some prev) :
    prev.size < g * quantum + 1 := by
  unfold granuleMinimalB at h
  simp only [hlut, hci, hprev, decide_eq_true_eq] at h
  exact h

/-- **§9.5 lookup minimality**, lifted from the evaluated `minimalLookupB` gate: the class the
emitted lookup selects for `req` has no smaller class that also fits — its immediate
predecessor is strictly below `req`. With `size_class_table_covers_all_small_requests`
(coverage) this pins the lookup to the unique smallest fitting class. -/
theorem size_class_lookup_minimal (hmin : minimalLookupB = true)
    (req : Nat) (h1 : 1 ≤ req) (h2 : req ≤ smallMax)
    {ci p : Nat} {prev : SizeClassRow}
    (hlut : sizeToClass[(req - 1) / quantum]? = some ci)
    (hci : ci = p + 1) (hprev : sizeClasses[p]? = some prev) :
    prev.size < req := by
  have hq : 0 < quantum := by decide
  have hdvd : quantum ∣ smallMax := by decide
  have hg : (req - 1) / quantum < smallMax / quantum := by
    have hle : (req - 1) / quantum ≤ (smallMax - 1) / quantum :=
      Nat.div_le_div_right (by omega)
    have hpred := pred_div_lt_of_dvd hdvd (show 0 < smallMax by decide)
    omega
  have hgmin : granuleMinimalB ((req - 1) / quantum) = true := by
    rw [minimalLookupB, List.all_eq_true] at hmin
    exact hmin _ (List.mem_range.mpr hg)
  have hlt := granuleMinimalB_elim ci hgmin hlut hci hprev
  have hle2 : (req - 1) / quantum * quantum + 1 ≤ req := by
    have := Nat.div_mul_le_self (req - 1) quantum
    omega
  omega

/-- **`MAX_ALIGN` soundness**, lifted from the evaluated `maxAlignOkB` gate: `maxAlign` is an
upper bound on every class's alignment, so the runtime `align > MAX_ALIGN` fast-reject can
never discard a request some class could actually serve. -/
theorem maxAlign_is_upper_bound (h : maxAlignOkB = true)
    {i : Nat} {r : SizeClassRow} (hr : sizeClasses[i]? = some r) :
    r.align ≤ maxAlign := by
  have hmem : r ∈ sizeClasses := List.mem_of_getElem? hr
  have heq : maxAlign = maxAlignOf sizeClasses := eq_of_beq h
  rw [heq]
  exact mem_align_le_maxAlignOf hmem

/-- **`huge_threshold` well-formedness**, lifted from the `hugeThresholdOkB` gate: the
medium/large boundary lies strictly above the small path and is a whole number of pages. -/
theorem huge_threshold_wellformed (h : hugeThresholdOkB = true) :
    smallMax < hugeThreshold ∧ hugeThreshold % pageSize = 0 := by
  unfold hugeThresholdOkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-! ## Spacing in the generated table -/

/-- Weaken the relation of an `Adjacent` chain pointwise. -/
theorem Adjacent.imp {α : Type _} {R S : α → α → Prop} (h : ∀ x y, R x y → S x y) :
    ∀ {l : List α}, Adjacent R l → Adjacent S l := by
  intro l
  induction l with
  | nil => exact fun _ => trivial
  | cons a rest ih =>
    cases rest with
    | nil => exact fun _ => trivial
    | cons b rest' => exact fun hp => ⟨h a b hp.1, ih hp.2⟩

theorem spacingStepB_iff {a b : SizeClassRow} : spacingStepB a b = true ↔ spacingStep a b := by
  unfold spacingStepB spacingStep
  by_cases h1 : b.size ≤ 48
  · simp [h1]
  · by_cases h2 : b.size ≤ 128
    · simp [h1, h2]
    · by_cases h3 : b.size ≤ 1024
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

/-- The Bool table predicate `spacingOk` is exactly the adjacent-pair chain of `spacingStep`. -/
theorem spacingOk_iff_adjacent (rows : List SizeClassRow) :
    spacingOk rows = true ↔ Adjacent spacingStep rows := by
  induction rows with
  | nil => simp [spacingOk, Adjacent]
  | cons a rest ih =>
    cases rest with
    | nil => simp [spacingOk, Adjacent]
    | cons b rest' =>
      rw [spacingOk, Bool.and_eq_true, ih, spacingStepB_iff]; exact Iff.rfl

/-- A bounded §9.4 ratio implies the global geometric bound: no class exceeds **twice** the
previous, so size-class rounding wastes < 50% (the headline §9.4 fragmentation guarantee). -/
theorem spacingStep_le_two {a b : SizeClassRow} (h : spacingStep a b) : b.size ≤ 2 * a.size := by
  unfold spacingStep at h
  by_cases h1 : b.size ≤ 48
  · rw [ite_eq_left h1] at h; omega
  · rw [ite_eq_right h1] at h
    by_cases h2 : b.size ≤ 128
    · rw [ite_eq_left h2] at h; omega
    · rw [ite_eq_right h2] at h
      by_cases h3 : b.size ≤ 1024
      · rw [ite_eq_left h3] at h; omega
      · rw [ite_eq_right h3] at h; omega

/-- **§9.4 holds for the emitted tuned table.** Given the generator-checked spacing gate
(`spacingOkB`, evaluated by `lake exe check`), every adjacent pair of *shipped* classes
satisfies its per-range geometric ratio — the §9.4 policy, re-verified in Lean on the real
72-class table rather than only on the parameterized uniform builder. -/
theorem generated_table_spacing (hsp : spacingOkB = true) :
    Adjacent spacingStep sizeClasses := (spacingOk_iff_adjacent _).mp hsp

/-- Corollary: on the shipped table no class is more than twice its predecessor. -/
theorem generated_table_spacing_le_two (hsp : spacingOkB = true) :
    Adjacent (fun a b => b.size ≤ 2 * a.size) sizeClasses :=
  (generated_table_spacing hsp).imp (fun _ _ => spacingStep_le_two)

end CadaTable
