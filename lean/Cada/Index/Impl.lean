-- SPDX-License-Identifier: MIT
import Cada.Memory.Refinement
import Cada.Word.Refinement

/-!
# The free-slot index

A bitmap with two summary levels, which finds the lowest free slot of up to
65,536 in three loads. A set leaf bit is a free slot; a set bit in the level
above is a word that is not 0. A pool of `cap` slots keeps it here:

| Words | Content |
|---|---|
| `2` | `cap` |
| `5` | the top word: which middle words are not 0 |
| `6 … 21` | the middle words: which leaf words are not 0 |
| `22 + cap …` | the leaf words, `⌈cap / 64⌉` of them: which slots are free |

`Index m cap free` says that the words at these places describe the set `free`.
-/

namespace Cada.Core

/-- Number of 64-bit words that hold `n` bits. -/
noncomputable def wordsFor (n : Nat) : Nat := (n + 63) / 64

/-- The index in `m` describes the free slots of a pool of `cap` slots. -/
structure Index (m : Mem) (cap : Nat) (free : Nat → Bool) : Prop where
  /-- There is a slot. -/
  pos : 0 < cap
  /-- An index is 16 bits. -/
  le : cap ≤ 65536
  /-- The index is inside the memory. -/
  room : 22 + cap + wordsFor cap ≤ m.size
  /-- The capacity is stored. -/
  stored : (m.read 2).toNat = cap
  /-- A leaf bit is set exactly for a free slot. -/
  leaf : ∀ j < wordsFor cap, ∀ b < 64,
    bit (m.read (22 + cap + j)) b = (decide (64 * j + b < cap) && free (64 * j + b))
  /-- A middle bit is set exactly for a leaf word that is not 0. -/
  mid : ∀ k < 16, ∀ b < 64, bit (m.read (6 + k)) b =
    (decide (64 * k + b < wordsFor cap) && decide (m.read (22 + cap + (64 * k + b)) ≠ 0))
  /-- A top bit is set exactly for a middle word that is not 0. -/
  top : ∀ k < 64, bit (m.read 5) k = (decide (k < 16) && decide (m.read (6 + k) ≠ 0))

theorem Index.words {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free) :
    0 < wordsFor cap ∧ wordsFor cap ≤ 1024 ∧ cap ≤ 64 * wordsFor cap := by
  have := h.pos; have := h.le; unfold wordsFor; omega

/-! ## Finding the lowest free slot -/

theorem toNat_addr {base i : UInt64} (hb : base.toNat ≤ 65558) (hi : i.toNat ≤ 65536) :
    (base + i).toNat = base.toNat + i.toNat := by
  rw [UInt64.toNat_add]; omega

section Find

variable {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free)
include h

theorem Index.size_gt : 22 < m.size := by have := h.room; have := h.pos; omega

/-- The top word's lowest bit names a middle word that is not 0. -/
theorem Index.top_low (hne : m.read 5 ≠ 0) :
    (lowest (m.read 5)).toNat < 16 ∧ m.read (6 + (lowest (m.read 5)).toNat) ≠ 0 := by
  obtain ⟨h1, h2, _⟩ := lowest_spec hne
  rw [h.top _ h1] at h2
  simpa using h2

end Find

/-- The memory holds an index of some capacity. The compiled functions ask for this
form, so that they take no capacity: one that only a specification reads would
otherwise be an argument of theirs. -/
def Indexed (m : Mem) : Prop := ∃ cap free, Index m cap free

/-- The memory holds an index that has slot `i`. -/
def HasSlot (m : Mem) (i : UInt64) : Prop := ∃ cap free, Index m cap free ∧ i.toNat < cap

/-- The words `findWord` reads are inside the memory. -/
theorem Indexed.find_room {m : Mem} (h : Indexed m) (hne : m.read 5 ≠ 0) :
    (6 + lowest (m.read 5)).toNat < m.size := by
  obtain ⟨cap, free, h⟩ := h
  have hs := h.size_gt
  have := (h.top_low hne).1
  rw [toNat_addr (by simp) (by omega)]; simp; omega

/-- The lowest leaf word that is not 0. When the first middle word is not 0, the answer is
one of its 64, and the top word is not needed: that is every call in a pool of at most
4,096 slots. -/
@[inline] def findWord (m : Mem) (h : Indexed m) (hne : m.read 5 ≠ 0) : UInt64 :=
  have hs : 22 < m.size := h.elim fun _ h => h.elim fun _ h => h.size_gt
  have hr := h.find_room hne
  let first := m.get 6 (by simp; omega)
  if first ≠ 0 then lowest first
  else
    let k := lowest (m.get 5 (by simp; omega))
    (k <<< 6) + lowest (m.get (6 + k) (by simpa [k] using hr))

section Places

variable {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free) {i : UInt64}
  (hi : i.toNat < cap)
include h hi

/-! ## Where the words of slot `i` are -/

theorem Index.leaf_place : (22 + m.read 2 + (i >>> (6 : UInt64))).toNat = 22 + cap + i.toNat / 64 ∧
    22 + cap + i.toNat / 64 < m.size ∧ i.toNat / 64 < wordsFor cap := by
  have hle := h.le
  have hr := h.room
  have hs := h.stored
  have hw : i.toNat / 64 < wordsFor cap := by unfold wordsFor; omega
  have e : (i >>> (6 : UInt64)).toNat = i.toNat / 64 := by simp [Nat.shiftRight_eq_div_pow]
  have e1 : (22 + m.read 2).toNat = 22 + cap := by
    rw [toNat_addr (by simp) (by omega), hs]; rfl
  refine ⟨?_, by omega, hw⟩
  rw [toNat_addr (by omega) (by omega), e1, e]

theorem Index.mid_place : (6 + (i >>> (12 : UInt64))).toNat = 6 + i.toNat / 64 / 64 ∧
    6 + i.toNat / 64 / 64 < 22 := by
  have hle := h.le
  have e : (i >>> (12 : UInt64)).toNat = i.toNat / 64 / 64 := by
    simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  refine ⟨?_, by omega⟩
  rw [toNat_addr (by simp) (by omega), e]; rfl

end Places

theorem toNat_shift6 (x : UInt64) : (x >>> (6 : UInt64)).toNat = x.toNat / 64 := by
  simp [Nat.shiftRight_eq_div_pow]

/-- The words of slot `i` are inside the memory. -/
theorem HasSlot.places {m : Mem} {i : UInt64} (h : HasSlot m i) :
    (22 + m.read 2 + (i >>> (6 : UInt64))).toNat < m.size ∧
      (6 + (i >>> (12 : UInt64))).toNat < 22 ∧ 22 < m.size := by
  obtain ⟨_, _, h, hi⟩ := h
  have hl := h.leaf_place hi
  have hk := h.mid_place hi
  exact ⟨by omega, by omega, h.size_gt⟩

/-- Marks slot `i` as not free. -/
@[inline] def dropSlot (m : Mem) (i : UInt64) (h : HasSlot m i) : Mem :=
  have ⟨hl, hk, hs⟩ := h.places
  let a := 22 + m.get 2 (by simp; omega) + (i >>> (6 : UInt64))
  have ha : a.toNat < m.size := by simp only [a, Mem.get_eq, UInt64.reduceToNat]; omega
  let leaf := m.get a ha ^^^ single (i &&& 63)
  let m1 := m.set a leaf ha
  if leaf = 0 then
    let k := 6 + (i >>> (12 : UInt64))
    have hm : k.toNat < m1.size := by simp only [m1, k, Mem.size_set]; omega
    let mid := m1.get k hm ^^^ single ((i >>> (6 : UInt64)) &&& 63)
    let m2 := m1.set k mid hm
    if mid = 0 then
      m2.set 5 (m2.get 5 (by simp [m2, m1]; omega) ^^^ single (i >>> (12 : UInt64)))
        (by simp [m2, m1]; omega)
    else m2
  else m1

/-- Marks slot `i` as free. -/
@[inline] def raiseSlot (m : Mem) (i : UInt64) (h : HasSlot m i) : Mem :=
  have ⟨hl, hk, hs⟩ := h.places
  let a := 22 + m.get 2 (by simp; omega) + (i >>> (6 : UInt64))
  have ha : a.toNat < m.size := by simp only [a, Mem.get_eq, UInt64.reduceToNat]; omega
  let leaf := m.get a ha
  let m1 := m.set a (leaf ||| single (i &&& 63)) ha
  if leaf = 0 then
    let k := 6 + (i >>> (12 : UInt64))
    have hm : k.toNat < m1.size := by simp only [m1, k, Mem.size_set]; omega
    let mid := m1.get k hm
    let m2 := m1.set k (mid ||| single ((i >>> (6 : UInt64)) &&& 63)) hm
    if mid = 0 then
      m2.set 5 (m2.get 5 (by simp [m2, m1]; omega) ||| single (i >>> (12 : UInt64)))
        (by simp [m2, m1]; omega)
    else m2
  else m1

/-- The memory holds an index that has leaf word `j`. -/
def HasWord (m : Mem) (j : UInt64) : Prop := ∃ cap free, Index m cap free ∧ j.toNat < wordsFor cap

theorem Index.word_place {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free)
    {j : UInt64} (hj : j.toNat < wordsFor cap) :
    (22 + m.read 2 + j).toNat = 22 + cap + j.toNat ∧ 22 + cap + j.toNat < m.size ∧
      (6 + (j >>> (6 : UInt64))).toNat = 6 + j.toNat / 64 ∧ 6 + j.toNat / 64 < 22 := by
  have hle := h.le
  have hr := h.room
  have hs := h.stored
  have hwd := h.words
  have e1 : (22 + m.read 2).toNat = 22 + cap := by
    rw [toNat_addr (by simp) (by omega), hs]; rfl
  refine ⟨by rw [toNat_addr (by omega) (by omega), e1], by omega, ?_, by omega⟩
  rw [toNat_addr (by simp) (by rw [toNat_shift6]; omega), toNat_shift6]; rfl

theorem HasWord.places {m : Mem} {j : UInt64} (h : HasWord m j) :
    (22 + m.read 2 + j).toNat < m.size ∧
      (6 + (j >>> (6 : UInt64))).toNat < 22 ∧ 22 < m.size := by
  obtain ⟨_, _, h, hj⟩ := h
  have := h.word_place hj
  exact ⟨by omega, by omega, h.size_gt⟩

/-- Leaves the slots of `l` free in leaf word `j`, where some were. The leaf words start
at `base`. -/
@[inline] def putLeaf (m : Mem) (base j l : UInt64) (hb : base = 22 + m.read 2)
    (h : HasWord m j) : Mem :=
  have ⟨hl, hk, hs⟩ := h.places
  let a := base + j
  have ha : a.toNat < m.size := by simp only [a, hb]; omega
  let m1 := m.set a l ha
  if l = 0 then
    let k := 6 + (j >>> (6 : UInt64))
    have hm : k.toNat < m1.size := by simp only [m1, k, Mem.size_set]; omega
    let mid := m1.get k hm ^^^ single (j &&& 63)
    let m2 := m1.set k mid hm
    if mid = 0 then
      m2.set 5 (m2.get 5 (by simp [m2, m1]; omega) ^^^ single (j >>> (6 : UInt64)))
        (by simp [m2, m1]; omega)
    else m2
  else m1

/-- Leaves the slots of `l` free in leaf word `j`: those that were, and others. The leaf
words start at `base`. -/
@[inline] def growLeaf (m : Mem) (base j l : UInt64) (hb : base = 22 + m.read 2)
    (h : HasWord m j) : Mem :=
  have ⟨hl, hk, hs⟩ := h.places
  let a := base + j
  have ha : a.toNat < m.size := by simp only [a, hb]; omega
  let old := m.get a ha
  let m1 := m.set a l ha
  if old = 0 then
    if l = 0 then m1
    else
      let k := 6 + (j >>> (6 : UInt64))
      have hm : k.toNat < m1.size := by simp only [m1, k, Mem.size_set]; omega
      let mid := m1.get k hm
      let m2 := m1.set k (mid ||| single (j &&& 63)) hm
      if mid = 0 then
        m2.set 5 (m2.get 5 (by simp [m2, m1]; omega) ||| single (j >>> (6 : UInt64)))
          (by simp [m2, m1]; omega)
      else m2
  else m1

end Cada.Core
