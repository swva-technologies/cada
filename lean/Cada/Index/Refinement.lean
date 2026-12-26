-- SPDX-License-Identifier: MIT
import Cada.Index.Impl

/-!
# The free-slot index: finding and changing slots

`findWord_spec` says that the search finds the lowest free slot. `dropSlot_spec` and
`raiseSlot_spec` say that the index then describes one free slot less, or one more.
-/

namespace Cada.Core

/-- Word `x` belongs to the index. -/
def InIndex (cap x : Nat) : Prop :=
  x = 2 ∨ 5 ≤ x ∧ x < 22 ∨ 22 + cap ≤ x ∧ x < 22 + cap + wordsFor cap

/-- Writes elsewhere leave the index as it was. -/
theorem Index.frame {m m' : Mem} {cap : Nat} {free free' : Nat → Bool} (h : Index m cap free)
    (hs : m'.size = m.size) (hr : ∀ x, InIndex cap x → m'.read x = m.read x)
    (hf : ∀ i < cap, free' i = free i) : Index m' cap free' := by
  refine ⟨h.pos, h.le, hs ▸ h.room, ?_, ?_, ?_, ?_⟩
  · rw [hr 2 (.inl rfl)]; exact h.stored
  · intro j hj b hb
    rw [hr _ (.inr (.inr ⟨by omega, by omega⟩)), h.leaf j hj b hb]
    by_cases hi : 64 * j + b < cap
    · rw [hf _ hi]
    · simp [hi]
  · intro k hk b hb
    rw [hr _ (.inr (.inl ⟨by omega, by omega⟩)), h.mid k hk b hb]
    by_cases hi : 64 * k + b < wordsFor cap
    · rw [hr _ (.inr (.inr ⟨by omega, by omega⟩))]
    · simp [hi]
  · intro k hk
    rw [hr 5 (.inr (.inl ⟨by omega, by omega⟩)), h.top k hk]
    by_cases hi : k < 16
    · rw [hr _ (.inr (.inl ⟨by omega, by omega⟩))]
    · simp [hi]

/-! ## Finding the lowest free slot -/

theorem toNat_join {j c : UInt64} (hj : j.toNat ≤ 1024) (hc : c.toNat < 64) :
    ((j <<< 6) + c).toNat = 64 * j.toNat + c.toNat := by
  rw [UInt64.toNat_add]; simp [Nat.shiftLeft_eq]; omega

section Find

variable {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free)
include h

/-- A middle word's lowest bit names a leaf word that is not 0. -/
theorem Index.mid_low {k : Nat} (hk : k < 16) (hne : m.read (6 + k) ≠ 0) :
    64 * k + (lowest (m.read (6 + k))).toNat < wordsFor cap ∧
      m.read (22 + cap + (64 * k + (lowest (m.read (6 + k))).toNat)) ≠ 0 := by
  obtain ⟨h1, h2, _⟩ := lowest_spec hne
  rw [h.mid k hk _ h1] at h2
  simpa using h2

/-- A leaf word's lowest bit names a free slot. -/
theorem Index.leaf_low {j : Nat} (hj : j < wordsFor cap) (hne : m.read (22 + cap + j) ≠ 0) :
    64 * j + (lowest (m.read (22 + cap + j))).toNat < cap ∧
      free (64 * j + (lowest (m.read (22 + cap + j))).toNat) = true := by
  obtain ⟨h1, h2, _⟩ := lowest_spec hne
  rw [h.leaf j hj _ h1] at h2
  simpa using h2

theorem Index.leaf_ne {i : Nat} (hi : i < cap) (hf : free i = true) :
    m.read (22 + cap + i / 64) ≠ 0 := by
  refine ne_zero_iff_bit.mpr ⟨i % 64, by omega, ?_⟩
  rw [h.leaf _ (by unfold wordsFor; omega) _ (by omega), show 64 * (i / 64) + i % 64 = i by omega]
  simp [hi, hf]

theorem Index.mid_ne {j : Nat} (hj : j < wordsFor cap) (hne : m.read (22 + cap + j) ≠ 0) :
    m.read (6 + j / 64) ≠ 0 := by
  have := h.words
  refine ne_zero_iff_bit.mpr ⟨j % 64, by omega, ?_⟩
  rw [h.mid _ (by omega) _ (by omega), show 64 * (j / 64) + j % 64 = j by omega]
  simp [hj, hne]

theorem Index.top_ne {k : Nat} (hk : k < 16) (hne : m.read (6 + k) ≠ 0) : m.read 5 ≠ 0 := by
  refine ne_zero_iff_bit.mpr ⟨k, by omega, ?_⟩
  rw [h.top _ (by omega)]
  simp [hk, hne]

/-- The top word is 0 exactly when no slot is free. -/
theorem Index.empty_iff : m.read 5 = 0 ↔ ∀ i < cap, free i = false := by
  have hw := h.words
  constructor
  · intro h0 i hi
    cases hf : free i with
    | false => rfl
    | true =>
      exact absurd h0 (h.top_ne (by omega)
        (h.mid_ne (by omega) (h.leaf_ne hi hf)))
  · intro ha
    refine Decidable.byContradiction fun hne => ?_
    obtain ⟨a1, a2⟩ := h.top_low hne
    obtain ⟨b1, b2⟩ := h.mid_low a1 a2
    obtain ⟨c1, c2⟩ := h.leaf_low b1 b2
    simp [ha _ c1] at c2

end Find

/-- `findWord` returns a word that is not 0, and no slot of a lower word is free. -/
theorem findWord_spec {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free)
    (hne : m.read 5 ≠ 0) :
    (findWord m ⟨cap, free, h⟩ hne).toNat < wordsFor cap ∧
      m.read (22 + cap + (findWord m ⟨cap, free, h⟩ hne).toNat) ≠ 0 ∧
      ∀ i < cap, i / 64 < (findWord m ⟨cap, free, h⟩ hne).toNat → free i = false := by
  have hw := h.words
  have hle := h.le
  -- it is enough to find the lowest middle word that is not 0
  have key : ∀ k < 16, m.read (6 + k) ≠ 0 → (∀ k' < k, m.read (6 + k') = 0) →
      (findWord m ⟨cap, free, h⟩ hne).toNat = 64 * k + (lowest (m.read (6 + k))).toNat →
      (findWord m ⟨cap, free, h⟩ hne).toNat < wordsFor cap ∧
        m.read (22 + cap + (findWord m ⟨cap, free, h⟩ hne).toNat) ≠ 0 ∧
        ∀ i < cap, i / 64 < (findWord m ⟨cap, free, h⟩ hne).toNat → free i = false := by
    intro k hk h1 h2 e
    obtain ⟨b0, -, b3⟩ := lowest_spec h1
    obtain ⟨b1, b2⟩ := h.mid_low hk h1
    rw [e]
    refine ⟨b1, b2, fun i hi hlt => ?_⟩
    cases hf : free i with
    | false => rfl
    | true =>
      exfalso
      have hj : i / 64 < wordsFor cap := by unfold wordsFor; omega
      have l1 := h.leaf_ne hi hf
      have l2 := h.mid_ne hj l1
      by_cases c : i / 64 / 64 < k
      · exact l2 (h2 _ c)
      · have u := h.mid k hk (i / 64 % 64) (by omega)
        rw [show 64 * k + i / 64 % 64 = i / 64 by omega, b3 _ (by omega)] at u
        simp [hj, l1] at u
  by_cases h5 : m.read 6 = 0
  · obtain ⟨a1, a2⟩ := h.top_low hne
    obtain ⟨-, -, a3⟩ := lowest_spec hne
    have b0 := (lowest_spec a2).1
    have ek : (6 + lowest (m.read 5)).toNat = 6 + (lowest (m.read 5)).toNat :=
      toNat_addr (by simp) (by omega)
    refine key _ a1 a2 (fun k' hk' => ?_) ?_
    · have := h.top k' (by omega)
      rw [a3 _ hk'] at this
      simpa [show k' < 16 by omega] using this.symm
    · unfold findWord
      simp only [Mem.get_eq, UInt64.reduceToNat, h5, ne_eq, not_true_eq_false, ite_false, ek]
      exact toNat_join (by omega) b0
  · refine key 0 (by omega) h5 (fun _ hk => absurd hk (Nat.not_lt_zero _)) ?_
    unfold findWord
    simp only [Mem.get_eq, UInt64.reduceToNat]
    rw [ite_eq_left h5]; simp

end Cada.Core

/-!
# Changing the free-slot index

`dropSlot` marks a slot as not free and `raiseSlot` marks it free. Each writes
one leaf word, and a summary word only when the word below it became 0 or
stopped being 0.
-/

namespace Cada.Core

/-- One level: bit `b` of word `k` is `q (64 k + b)`, and 0 past `n`. -/
def Level (n K : Nat) (P : Nat → UInt64) (q : Nat → Bool) : Prop :=
  ∀ k < K, ∀ b < 64, bit (P k) b = (decide (64 * k + b < n) && q (64 * k + b))

theorem Level.update {n K : Nat} {P P' : Nat → UInt64} {q q' : Nat → Bool} {i : Nat} {w : UInt64}
    (h : Level n K P q) (hi : i < n)
    (hP : ∀ k < K, P' k = if k = i / 64 then w else P k)
    (hw : ∀ b < 64, bit w b = if b = i % 64 then q' i else bit (P (i / 64)) b)
    (hq : ∀ j < n, j ≠ i → q' j = q j) : Level n K P' q' := by
  intro k hk b hb
  rw [hP k hk]
  by_cases hki : k = i / 64
  · subst hki
    rw [ite_eq_left rfl, hw b hb]
    by_cases hbi : b = i % 64
    · subst hbi
      rw [ite_eq_left rfl, show 64 * (i / 64) + i % 64 = i by omega]
      simp [hi]
    · rw [ite_eq_right hbi, h _ hk b hb]
      by_cases hn : 64 * (i / 64) + b < n
      · rw [hq _ hn (by omega)]
      · simp [hn]
  · rw [ite_eq_right hki, h k hk b hb]
    by_cases hn : 64 * k + b < n
    · rw [hq _ hn (by omega)]
    · simp [hn]

/-- The three levels, seen alike. -/
theorem Index.levels {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free) :
    Level cap (wordsFor cap) (fun j => m.read (22 + cap + j)) free ∧
    Level (wordsFor cap) 16 (fun k => m.read (6 + k))
      (fun j => decide (m.read (22 + cap + j) ≠ 0)) ∧
    Level 16 1 (fun _ => m.read 5) (fun k => decide (m.read (6 + k) ≠ 0)) := by
  refine ⟨h.leaf, h.mid, fun k hk b hb => ?_⟩
  obtain rfl : k = 0 := by omega
  simpa using h.top b hb

theorem Index.of_levels {m : Mem} {cap : Nat} {free : Nat → Bool} (pos : 0 < cap)
    (le : cap ≤ 65536) (room : 22 + cap + wordsFor cap ≤ m.size)
    (stored : (m.read 2).toNat = cap)
    (h1 : Level cap (wordsFor cap) (fun j => m.read (22 + cap + j)) free)
    (h2 : Level (wordsFor cap) 16 (fun k => m.read (6 + k))
      (fun j => decide (m.read (22 + cap + j) ≠ 0)))
    (h3 : Level 16 1 (fun _ => m.read 5) (fun k => decide (m.read (6 + k) ≠ 0))) :
    Index m cap free :=
  ⟨pos, le, room, stored, h1, h2, fun b hb => by simpa using h3 0 (by omega) b hb⟩

/-! ## Where the words of slot `i` are -/

theorem toNat_low6 (x : UInt64) : (x &&& 63).toNat = x.toNat % 64 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 6

theorem toNat_shift12 (x : UInt64) : (x >>> (12 : UInt64)).toNat = x.toNat / 64 / 64 := by
  simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

/-- What a change of slot `i`'s free bit does to the memory. -/
structure Updated (m m' : Mem) (cap : Nat) (free' : Nat → Bool) : Prop where
  /-- The index describes the new set. -/
  index : Index m' cap free'
  /-- The memory is as large as before. -/
  size : m'.size = m.size
  /-- Nothing outside the bitmap changed. -/
  frame : ∀ x, ¬ (5 ≤ x ∧ x < 22) → ¬ (22 + cap ≤ x ∧ x < 22 + cap + wordsFor cap) →
    m'.read x = m.read x

/-- The common shape of all updates: new words for one leaf word and the words above it. -/
theorem Index.replace {m m' : Mem} {cap : Nat} {free free' : Nat → Bool} (h : Index m cap free)
    {j : Nat} (hj : j < wordsFor cap) {l w t : UInt64} (hs : m'.size = m.size)
    (hr : ∀ x, m'.read x = if x = 22 + cap + j then l else
      if x = 6 + j / 64 then w else if x = 5 then t else m.read x)
    (hl : ∀ b < 64, bit l b = (decide (64 * j + b < cap) && free' (64 * j + b)))
    (hf : ∀ i < cap, i / 64 ≠ j → free' i = free i)
    (hw : ∀ b < 64, bit w b = if b = j % 64 then decide (l ≠ 0)
      else bit (m.read (6 + j / 64)) b)
    (ht : ∀ b < 64, bit t b = if b = j / 64 then decide (w ≠ 0) else bit (m.read 5) b) :
    Updated m m' cap free' := by
  have hle := h.le
  have hwd := h.words
  obtain ⟨L1, L2, L3⟩ := h.levels
  refine ⟨.of_levels h.pos hle (hs ▸ h.room) ?_ ?_ ?_ ?_, hs, ?_⟩
  · rw [hr, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]; exact h.stored
  · intro k hk b hb
    simp only [hr]
    by_cases e : k = j
    · subst e; rw [ite_eq_left rfl]; exact hl b hb
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), L1 k hk b hb]
      by_cases hn : 64 * k + b < cap
      · rw [hf _ hn (by omega)]
      · simp [hn]
  · refine L2.update hj (w := w) (fun k hk => ?_) (fun b hb => ?_) (fun j' hj' hne => ?_)
    · simp only [hr]
      rw [ite_eq_right (by omega)]
      by_cases e : k = j / 64
      · subst e; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e]
    · rw [hw b hb]; simp [hr]
    · simp only [hr]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · refine L3.update (i := j / 64) (by omega) (w := t) (fun k hk => ?_) (fun b hb => ?_)
      (fun j' hj' hne => ?_)
    · simp only [hr]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [ite_true]
      rw [ite_eq_left (by omega)]
    · rw [ht b hb, show j / 64 % 64 = j / 64 by omega]
      simp only [hr]
      rw [ite_eq_right (show ¬ 6 + j / 64 = 22 + cap + j by omega)]
      simp only [ite_true]
    · simp only [hr]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro x h1 h2
    rw [hr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem putLeaf_spec {m : Mem} {cap : Nat} {free free' : Nat → Bool} (h : Index m cap free)
    (j l : UInt64) (hj : j.toNat < wordsFor cap) (n1 : m.read (22 + cap + j.toNat) ≠ 0)
    (hl : ∀ b < 64, bit l b = (decide (64 * j.toNat + b < cap) && free' (64 * j.toNat + b)))
    (hf : ∀ i < cap, i / 64 ≠ j.toNat → free' i = free i) {base : UInt64} (hb : base = 22 + m.read 2)
    (hh : HasWord m j) : Updated m (putLeaf m base j l hb hh) cap free' := by
  subst hb
  have hle := h.le
  have hwd := h.words
  obtain ⟨pa, ps, pk, pk'⟩ := h.word_place hj
  have n2 := h.mid_ne hj n1
  -- the bits of word `j` are set at both levels above it
  have b2 : bit (m.read (6 + j.toNat / 64)) (j.toNat % 64) = true := by
    rw [h.mid _ (by omega) _ (by omega), show 64 * (j.toNat / 64) + j.toNat % 64 = j.toNat by omega]
    simp [hj, n1]
  have b3 : bit (m.read 5) (j.toNat / 64) = true := by
    rw [h.top _ (by omega)]
    have : j.toNat / 64 < 16 := by omega
    simp [this, n2]
  have c2 : (j &&& 63).toNat = j.toNat % 64 := toNat_low6 j
  have c3 : (j >>> (6 : UInt64)).toNat = j.toNat / 64 := toNat_shift6 j
  have W : ∀ b < 64, bit (m.read (6 + j.toNat / 64) ^^^ single (j &&& 63)) b =
      if b = j.toNat % 64 then false else bit (m.read (6 + j.toNat / 64)) b := by
    intro b _
    rw [bit_xor_single (by omega) (by rw [c2]; exact b2), c2]
    by_cases e : b = j.toNat % 64 <;> simp [e]
  have T : ∀ b < 64, bit (m.read 5 ^^^ single (j >>> (6 : UInt64))) b =
      if b = j.toNat / 64 then false else bit (m.read 5) b := by
    intro b _
    rw [bit_xor_single (by omega) (by rw [c3]; exact b3), c3]
    by_cases e : b = j.toNat / 64 <;> simp [e]
  unfold putLeaf
  simp only [Mem.get_eq, UInt64.reduceToNat, Mem.read_set, pa, pk]
  simp only [show ¬ 6 + j.toNat / 64 = 22 + cap + j.toNat by omega,
    show ¬ 5 = 6 + j.toNat / 64 by omega, show ¬ 5 = 22 + cap + j.toNat by omega, ite_false]
  split
  next z =>
    split
    next z' =>
      refine h.replace hj (l := l) (w := _) (t := _) (by simp) (fun x => ?_) hl hf
        (fun b hb => by rw [W b hb, z]; simp) (fun b hb => by rw [T b hb, z']; simp)
      simp only [Mem.read_set, UInt64.reduceToNat, pa, pk]
      by_cases x1 : x = 5
      · subst x1
        rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      · rw [ite_eq_right x1, ite_eq_right x1]
        by_cases x2 : x = 6 + j.toNat / 64
        · subst x2; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
        · rw [ite_eq_right x2, ite_eq_right x2]
    next z' =>
      refine h.replace hj (l := l) (w := _) (t := m.read 5) (by simp) (fun x => ?_) hl hf
        (fun b hb => by rw [W b hb, z]; simp) (fun b hb => ?_)
      · simp only [Mem.read_set, pa, pk]
        by_cases x1 : x = 5
        · subst x1
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left rfl]
        · rw [ite_eq_right x1]
          by_cases x2 : x = 6 + j.toNat / 64
          · subst x2; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
          · rw [ite_eq_right x2, ite_eq_right x2]
      · by_cases e : b = j.toNat / 64
        · subst e; simp [b3, z']
        · simp [e]
  next z =>
    refine h.replace hj (l := l) (w := m.read (6 + j.toNat / 64)) (t := m.read 5)
      (by simp) (fun x => ?_) hl hf (fun b hb => ?_) (fun b hb => ?_)
    · simp only [Mem.read_set, pa]
      by_cases x1 : x = 5
      · subst x1; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left rfl]
      · rw [ite_eq_right x1]
        by_cases x2 : x = 6 + j.toNat / 64
        · subst x2; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        · rw [ite_eq_right x2]
    · by_cases e : b = j.toNat % 64
      · subst e; simp [b2, z]
      · simp [e]
    · by_cases e : b = j.toNat / 64
      · subst e; simp [b3, n2]
      · simp [e]

/-- `dropSlot` is `putLeaf` with the slot's bit cleared. -/
theorem dropSlot_eq {m : Mem} {i : UInt64} (h : HasSlot m i) (h' : HasWord m (i >>> (6 : UInt64)))
    (ha : (22 + m.read 2 + (i >>> (6 : UInt64))).toNat < m.size) : dropSlot m i h =
      putLeaf m (22 + m.read 2) (i >>> (6 : UInt64)) (m.get _ ha ^^^ single (i &&& 63)) rfl h' := by
  have e : (i >>> (6 : UInt64)) >>> (6 : UInt64) = i >>> (12 : UInt64) := by
    rw [← UInt64.toNat_inj, toNat_shift6, toNat_shift6, toNat_shift12]
  unfold dropSlot putLeaf
  simp only [e, Mem.get_eq, UInt64.reduceToNat]

theorem dropSlot_spec {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free)
    (i : UInt64) (hi : i.toNat < cap) (hf : free i.toNat = true) :
    Updated m (dropSlot m i ⟨cap, free, h, hi⟩) cap (fun j => free j && decide (j ≠ i.toNat)) := by
  obtain ⟨pa, ps, pw⟩ := h.leaf_place hi
  have c0 := toNat_shift6 i
  have n1 := h.leaf_ne hi hf
  have b1 : bit (m.read (22 + cap + i.toNat / 64)) (i.toNat % 64) = true := by
    rw [h.leaf _ pw _ (by omega), show 64 * (i.toNat / 64) + i.toNat % 64 = i.toNat by omega]
    simp [hi, hf]
  have c1 : (i &&& 63).toNat = i.toNat % 64 := toNat_low6 i
  have hw : (i >>> (6 : UInt64)).toNat < wordsFor cap := by rw [c0]; exact pw
  have e := dropSlot_eq (m := m) (i := i) ⟨cap, free, h, hi⟩ ⟨cap, free, h, hw⟩ (by omega)
  refine (congrArg (Updated m · cap _) e).mpr ?_
  refine putLeaf_spec h _ _ hw (by rw [c0]; exact n1) (fun b hb => ?_) (fun j _ hne => ?_) rfl _
  · rw [Mem.get_eq, pa, c0, bit_xor_single (by omega) (by rw [c1]; exact b1), c1, h.leaf _ pw b hb,
      Bool.and_assoc]
    congr 2
    rw [← decide_not]
    exact decide_eq_decide.mpr (by omega)
  · have : j ≠ i.toNat := by rw [c0] at hne; omega
    simp [this]

theorem or_single_ne_zero (x : UInt64) {c : UInt64} (hc : c.toNat < 64) : x ||| single c ≠ 0 :=
  ne_zero_iff_bit.mpr ⟨c.toNat, hc, by simp [bit_or_single hc]⟩

theorem growLeaf_spec {m : Mem} {cap : Nat} {free free' : Nat → Bool} (h : Index m cap free)
    (j l : UInt64) (hj : j.toNat < wordsFor cap) (n1 : m.read (22 + cap + j.toNat) ≠ 0 → l ≠ 0)
    (hl : ∀ b < 64, bit l b = (decide (64 * j.toNat + b < cap) && free' (64 * j.toNat + b)))
    (hf : ∀ i < cap, i / 64 ≠ j.toNat → free' i = free i) {base : UInt64} (hb : base = 22 + m.read 2)
    (hh : HasWord m j) : Updated m (growLeaf m base j l hb hh) cap free' := by
  subst hb
  have hle := h.le
  have hwd := h.words
  obtain ⟨pa, ps, pk, pk'⟩ := h.word_place hj
  have c2 : (j &&& 63).toNat = j.toNat % 64 := toNat_low6 j
  have c3 : (j >>> (6 : UInt64)).toNat = j.toNat / 64 := toNat_shift6 j
  -- each word above has its bit exactly when the word below is not 0
  have b2 : bit (m.read (6 + j.toNat / 64)) (j.toNat % 64) =
      decide (m.read (22 + cap + j.toNat) ≠ 0) := by
    rw [h.mid _ (by omega) _ (by omega), show 64 * (j.toNat / 64) + j.toNat % 64 = j.toNat by omega]
    simp [hj]
  have b3 : bit (m.read 5) (j.toNat / 64) = decide (m.read (6 + j.toNat / 64) ≠ 0) := by
    rw [h.top _ (by omega)]
    have : j.toNat / 64 < 16 := by omega
    simp [this]
  have keep : decide (m.read (22 + cap + j.toNat) ≠ 0) = decide (l ≠ 0) →
      Updated m (m.set (22 + m.read 2 + j) l (by omega)) cap free' := by
    intro e
    refine h.replace hj (l := l) (w := m.read (6 + j.toNat / 64)) (t := m.read 5)
      (by simp) (fun x => ?_) hl hf (fun b hb => ?_) (fun b hb => ?_)
    · simp only [Mem.read_set, pa]
      by_cases x1 : x = 5
      · subst x1; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left rfl]
      · rw [ite_eq_right x1]
        by_cases x2 : x = 6 + j.toNat / 64
        · subst x2; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        · rw [ite_eq_right x2]
    · split
      next e' => rw [e', b2, e]
      next => rfl
    · split
      next e' => rw [e', b3]
      next => rfl
  have W : ∀ b < 64, bit (m.read (6 + j.toNat / 64) ||| single (j &&& 63)) b =
      if b = j.toNat % 64 then true else bit (m.read (6 + j.toNat / 64)) b := by
    intro b _
    rw [bit_or_single (by omega), c2]
    by_cases e : b = j.toNat % 64 <;> simp [e]
  have T : ∀ b < 64, bit (m.read 5 ||| single (j >>> (6 : UInt64))) b =
      if b = j.toNat / 64 then true else bit (m.read 5) b := by
    intro b _
    rw [bit_or_single (by omega), c3]
    by_cases e : b = j.toNat / 64 <;> simp [e]
  have Z2 := or_single_ne_zero (m.read (6 + j.toNat / 64)) (c := j &&& 63) (by omega)
  unfold growLeaf
  simp only [Mem.get_eq, UInt64.reduceToNat, Mem.read_set, pa, pk]
  simp only [show ¬ 6 + j.toNat / 64 = 22 + cap + j.toNat by omega,
    show ¬ 5 = 6 + j.toNat / 64 by omega, show ¬ 5 = 22 + cap + j.toNat by omega, ite_false]
  split
  next z =>
    split
    next z1 => exact keep (by simp [z, z1])
    next z1 =>
      split
      next z' =>
        refine h.replace hj (l := l) (w := _) (t := _) (by simp) (fun x => ?_) hl hf
          (fun b hb => by rw [W b hb]; simp [z1])
          (fun b hb => by rw [T b hb]; simp only [Z2, ne_eq, not_false_eq_true, decide_true])
        simp only [Mem.read_set, UInt64.reduceToNat, pa, pk]
        by_cases x1 : x = 5
        · subst x1
          rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        · rw [ite_eq_right x1, ite_eq_right x1]
          by_cases x2 : x = 6 + j.toNat / 64
          · subst x2; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
          · rw [ite_eq_right x2, ite_eq_right x2]
      next z' =>
        refine h.replace hj (l := l) (w := _) (t := m.read 5) (by simp) (fun x => ?_) hl hf
          (fun b hb => by rw [W b hb]; simp [z1]) (fun b hb => ?_)
        · simp only [Mem.read_set, pa, pk]
          by_cases x1 : x = 5
          · subst x1
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left rfl]
          · rw [ite_eq_right x1]
            by_cases x2 : x = 6 + j.toNat / 64
            · subst x2; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
            · rw [ite_eq_right x2, ite_eq_right x2]
        · split
          next e => rw [e, b3]; simp [z', Z2]
          next => rfl
  next z => exact keep (by simp [z, n1 z])

/-- `raiseSlot` is `growLeaf` with the slot's bit set. -/
theorem raiseSlot_eq {m : Mem} {i : UInt64} (h : HasSlot m i) (h' : HasWord m (i >>> (6 : UInt64)))
    (ha : (22 + m.read 2 + (i >>> (6 : UInt64))).toNat < m.size) : raiseSlot m i h =
      growLeaf m (22 + m.read 2) (i >>> (6 : UInt64)) (m.get _ ha ||| single (i &&& 63)) rfl h' := by
  have e : (i >>> (6 : UInt64)) >>> (6 : UInt64) = i >>> (12 : UInt64) := by
    rw [← UInt64.toNat_inj, toNat_shift6, toNat_shift6, toNat_shift12]
  have z := or_single_ne_zero (m.read (22 + m.read 2 + (i >>> (6 : UInt64))).toNat) (c := i &&& 63)
    (by rw [toNat_low6]; omega)
  unfold raiseSlot growLeaf
  simp only [e, Mem.get_eq, UInt64.reduceToNat, z, ite_false]

theorem raiseSlot_spec {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free)
    (i : UInt64) (hi : i.toNat < cap) :
    Updated m (raiseSlot m i ⟨cap, free, h, hi⟩) cap (fun j => free j || decide (j = i.toNat)) := by
  obtain ⟨pa, ps, pw⟩ := h.leaf_place hi
  have c0 := toNat_shift6 i
  have c1 : (i &&& 63).toNat = i.toNat % 64 := toNat_low6 i
  have hw : (i >>> (6 : UInt64)).toNat < wordsFor cap := by rw [c0]; exact pw
  have e := raiseSlot_eq (m := m) (i := i) ⟨cap, free, h, hi⟩ ⟨cap, free, h, hw⟩ (by omega)
  refine (congrArg (Updated m · cap _) e).mpr ?_
  refine growLeaf_spec h _ _ hw (fun _ => or_single_ne_zero _ (by omega)) (fun b hb => ?_)
    (fun j _ hne => ?_) rfl _
  · rw [Mem.get_eq, pa, c0, bit_or_single (by omega), c1, h.leaf _ pw b hb]
    by_cases e : b = i.toNat % 64
    · have : 64 * (i.toNat / 64) + b = i.toNat := by omega
      simp [e, show 64 * (i.toNat / 64) + i.toNat % 64 = i.toNat by omega, hi]
    · have : 64 * (i.toNat / 64) + b ≠ i.toNat := by omega
      simp [e, this]
  · have : j ≠ i.toNat := by rw [c0] at hne; omega
    simp [this]

end Cada.Core
