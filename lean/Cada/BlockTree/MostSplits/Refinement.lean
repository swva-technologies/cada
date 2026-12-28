-- SPDX-License-Identifier: MIT
import Cada.BlockTree.MostSplits.Impl
import Cada.BlockTree.Refinement

/-!
# A number of splits that is always enough: the core does what its specification says

`mostSplits_eq`: for every tree and every list of demands that the wanted counts describe, the
core gives the specification's number.
-/

namespace Cada.BlockTree

/-- Some free block is above order `k` exactly when the largest is. -/
theorem lt_largestFree {s : State} {k : Nat} : k < s.largestFree ↔ ∃ f ∈ s.free, k < f.order := by
  unfold State.largestFree
  generalize s.free = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons, exists_eq_or_imp, ← ih]; omega

/-- The demands of order `k` or less. -/
noncomputable def upTo (ds : List Demand) (k : Nat) : Nat :=
  (ds.filter fun d => d.order ≤ k).length

/-- Adding up, over the orders below `n`, the demands of that order or less. -/
theorem sum_below (ds : List Demand) (n : Nat) :
    (ds.map fun d => n - d.order).sum = ((List.range n).map (upTo ds)).sum := by
  induction n with
  | zero =>
    simp only [Nat.zero_sub, List.range_zero, List.map_nil, List.sum_nil]
    induction ds with
    | nil => rfl
    | cons d ds ih => simp [ih]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    clear ih
    unfold upTo
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases h : d.order ≤ n <;> simp [h] <;> omega

end Cada.BlockTree

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree State upTo sum_below lt_largestFree)

/-- `addUpTo` is the sum of two numbers, or the limit. -/
theorem toNat_addUpTo {most x y : UInt64} (hx : x ≤ most) :
    (addUpTo most x y).toNat = min most.toNat (x.toNat + y.toNat) := by
  have hx' : x.toNat ≤ most.toNat := hx
  have hm := most.toNat_lt
  unfold addUpTo
  split
  next h =>
    have h' := UInt64.le_iff_toNat_le.mp h
    rw [toNat_sub hx] at h'; omega
  next h =>
    have h' : ¬ (most - x).toNat ≤ y.toNat := h
    rw [toNat_sub hx] at h'
    rw [UInt64.toNat_add]; omega

/-- A free block of level `b` in a tree is a bit of its summary. -/
theorem hasFree_iff {m₀ b : Nat} (t : Tree) : ∀ {x l : Nat}, t.WellFormed 0 l →
    (hasFree l b t = true ↔ ∃ f ∈ t.freeBlocks x (l + m₀), f.order = b + m₀) := by
  induction t with
  | free => intro x l _; simp [hasFree, Tree.freeBlocks]; omega
  | live => intro x l _; simp [hasFree, Tree.freeBlocks]
  | node u v hu hv =>
    intro x l ⟨h0, h1, h2⟩
    have e : l + m₀ - 1 = l - 1 + m₀ := by omega
    simp only [hasFree, Tree.freeBlocks, Bool.or_eq_true, List.mem_append, e, or_and_right,
      exists_or]
    rw [hu (x := x) h1, hv (x := x + 2 ^ (l - 1 + m₀)) h2]

/-- What the roots' summaries say about free blocks. -/
theorem freeAbove_iff {m : Mem} (h : Wf m) (k : UInt64) (hk : k.toNat < 64) :
    freeAbove (gather m h 0 0 &&& 0x7fffffff) (m.read 4) k = true ↔
      k.toNat < (stateOf m).largestFree := by
  have en : (m.read 4).toNat = minOf m := rfl
  have bu : ∀ b, bit (gather m h 0 0 &&& 0x7fffffff) b = true ↔
      ∃ f ∈ (stateOf m).free, f.order = b + minOf m := by
    intro b
    rw [bit_and, bit_mask (x := 0x7fffffff) (w := 31) (by decide), Bool.and_eq_true,
      decide_eq_true_eq, bit_gather]
    have e : ∀ s < count m, (hasFree (levelOf m s) b (treeOf m s) = true ↔
        ∃ f ∈ (treeOf m s).freeBlocks (offsetOf m s) (levelOf m s + minOf m),
          f.order = b + minOf m) := fun s hs => hasFree_iff _ (h.holds s hs).fits
    constructor
    · rintro ⟨h1 | ⟨s, -, h2, h3⟩, h4⟩
      · simp [bit] at h1
      · rw [(h.bits h2 (by omega)).1] at h3
        obtain ⟨f, h5, h6⟩ := (e s h2).mp h3
        exact ⟨f, Cada.BlockTree.mem_free.mpr
          ⟨_, List.mem_map.mpr ⟨s, List.mem_range.mpr h2, rfl⟩, h5⟩, h6⟩
    · rintro ⟨f, h1, h2⟩
      obtain ⟨p, h3, h4⟩ := Cada.BlockTree.mem_free.mp h1
      obtain ⟨s, h5, rfl⟩ := List.mem_map.mp h3
      have h5 := List.mem_range.mp h5
      have h6 := (e s h5).mpr ⟨f, h4, h2⟩
      have h7 := hasFree_le _ h6
      have h8 := (h.room s h5).level
      exact ⟨.inr ⟨s, by simp, h5, by rw [(h.bits h5 (by omega)).1]; exact h6⟩, by omega⟩
  rw [lt_largestFree]
  have hge : ∀ f ∈ (stateOf m).free, minOf m ≤ f.order := fun f hf =>
    (Cada.BlockTree.free_geometry h.invariant hf).2.2
  generalize gather m h 0 0 &&& 0x7fffffff = w at bu
  unfold freeAbove
  by_cases hm : m.read 4 ≤ k
  · have hm' : minOf m ≤ k.toNat := hm
    have es : (k - m.read 4).toNat = k.toNat - minOf m := toNat_sub hm
    rw [ite_eq_left hm]
    simp only [decide_eq_true_eq]
    rw [ne_zero_iff_bit]
    constructor
    · rintro ⟨b, -, hb⟩
      rw [bit_shr (by decide), bit_shr (by omega), es, bu] at hb
      obtain ⟨f, h1, h2⟩ := hb
      have : (1 : UInt64).toNat = 1 := rfl
      exact ⟨f, h1, by omega⟩
    · rintro ⟨f, h1, h2⟩
      have hb := (bu (f.order - minOf m)).mpr ⟨f, h1, by omega⟩
      have hlt : f.order - minOf m < 64 := by
        refine Nat.lt_of_not_le fun hx => ?_
        rw [bit_ge hx] at hb; cases hb
      refine ⟨f.order - k.toNat - 1, by omega, ?_⟩
      rw [bit_shr (by decide), bit_shr (by omega), es, show k.toNat - minOf m +
        ((1 : UInt64).toNat + (f.order - k.toNat - 1)) = f.order - minOf m by
          have : (1 : UInt64).toNat = 1 := rfl
          omega]
      exact hb
  · have hm' : ¬ minOf m ≤ k.toNat := hm
    rw [ite_eq_right hm]
    simp only [decide_eq_true_eq]
    rw [ne_zero_iff_bit]
    constructor
    · rintro ⟨b, -, hb⟩
      obtain ⟨f, h1, h2⟩ := (bu b).mp hb
      exact ⟨f, h1, by omega⟩
    · rintro ⟨f, h1, h2⟩
      have h3 := hge f h1
      have hb := (bu (f.order - minOf m)).mpr ⟨f, h1, by omega⟩
      refine ⟨f.order - minOf m, Nat.lt_of_not_le fun hx => ?_, hb⟩
      rw [bit_ge hx] at hb; cases hb

/-- `boundFrom` adds up the demands of each order below the largest free block, up to a limit. -/
theorem boundFrom_spec {m : Mem} (h : Wf m) (c : Wanted) {ds : List Cada.BlockTree.Demand}
    (ht : Tallies c ds) (most k sum acc : UInt64) (hk : k.toNat ≤ 64)
    (hle : k.toNat ≤ (stateOf m).largestFree)
    (hs : sum.toNat = min most.toNat (ds.filter fun d => d.order < k.toNat).length)
    (ha : acc.toNat = min most.toNat ((List.range k.toNat).map (upTo ds)).sum) :
    (boundFrom c (gather m h 0 0 &&& 0x7fffffff) (m.read 4) most k sum acc).toNat =
      min most.toNat ((List.range (stateOf m).largestFree).map (upTo ds)).sum := by
  have htop : (stateOf m).largestFree ≤ 63 := by
    refine Nat.le_of_not_lt fun hx => ?_
    obtain ⟨f, h1, h2⟩ := lt_largestFree.mp hx
    have := Cada.BlockTree.free_order_le h.invariant h1
    have := topOrder_le h (ds := []) (by simp)
    have := (Cada.BlockTree.le_topOrder (stateOf m) []).1
    omega
  induction k, sum, acc using boundFrom.induct (c := c)
    (w := gather m h 0 0 &&& 0x7fffffff) (mn := m.read 4) (most := most) with
  | case1 k sum acc hlt hf sum' ih =>
    have hlt' : k.toNat < 64 := hlt
    have e : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hf' := (freeAbove_iff h k hlt').mp hf
    have hsl : sum ≤ most := by rw [UInt64.le_iff_toNat_le]; omega
    have hal : acc ≤ most := by rw [UInt64.le_iff_toNat_le]; omega
    have count : (ds.filter fun d => d.order < k.toNat + 1).length =
        (ds.filter fun d => d.order < k.toNat).length +
          (ds.filter fun d => d.order = k.toNat).length := by
      clear ht hs ha ih sum'
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        simp only [List.filter_cons]
        rcases Nat.lt_trichotomy d.order k.toNat with h' | h' | h'
        · simp [h', show d.order < k.toNat + 1 by omega, show ¬ d.order = k.toNat by omega]
          omega
        · simp [h']; omega
        · simp [show ¬ d.order < k.toNat + 1 by omega, show ¬ d.order < k.toNat by omega,
            show ¬ d.order = k.toNat by omega, ih]
    have hs' : sum'.toNat = min most.toNat (ds.filter fun d => d.order < k.toNat + 1).length := by
      simp only [sum', toNat_addUpTo hsl, Mem.get_eq, ht.2 k.toNat hlt', count]
      omega
    rw [boundFrom, dite_eq_left hlt, ite_eq_left hf]
    refine ih ?_ ?_ ?_ ?_
    · omega
    · omega
    · rw [e]; exact hs'
    · rw [toNat_addUpTo hal, hs', e, Cada.BlockTree.sum_range_succ, ha]
      have : upTo ds k.toNat = (ds.filter fun d => d.order < k.toNat + 1).length := by
        unfold upTo; congr 1
      omega
  | case2 k sum acc hlt hf =>
    have hlt' : k.toNat < 64 := hlt
    have hf' : ¬ k.toNat < (stateOf m).largestFree := fun x => hf ((freeAbove_iff h k hlt').mpr x)
    rw [boundFrom, dite_eq_left hlt, ite_eq_right hf, ha,
      show (stateOf m).largestFree = k.toNat by omega]
  | case3 k sum acc hlt =>
    have hlt' : ¬ k.toNat < 64 := hlt
    omega

/-- The core's answer is the specification's, for every list with the counts it is
given. -/
theorem mostSplits_eq (p : BlockTree) (c : Wanted) {ds : List Cada.BlockTree.Demand}
    (ht : Tallies c ds) :
    (mostSplitsAll p c).toNat = Cada.BlockTree.mostSplits p.state ds := by
  have h1 := splits_eq p c ht
  unfold mostSplitsAll Cada.BlockTree.mostSplits
  rw [h1]
  unfold splitsReply
  by_cases hn : (splitsAll p c).toNat < 2 ^ 63
  · have hn' : splitsAll p c < 0x8000000000000000 := hn
    rw [ite_eq_left hn, ite_eq_left hn']
  · have hn' : ¬ splitsAll p c < 0x8000000000000000 := hn
    rw [ite_eq_right hn, ite_eq_right hn']
    dsimp only
    rw [Mem.get_eq]
    have hm : (mostDividedAll p - dividedAll p).toNat =
        p.state.config.maxNodes - p.state.nodes := by
      have := Cada.BlockTree.nodes_le p.wf.invariant
      rw [toNat_sub (by
        rw [UInt64.le_iff_toNat_le, divided_eq, mostDivided_eq]; exact this),
        divided_eq, mostDivided_eq]
    have h2 := boundFrom_spec p.wf c ht (mostDividedAll p - dividedAll p) 0 0 0
      (by simp) (by simp)
      (by rw [List.filter_eq_nil_iff.mpr (by simp)]; exact (Nat.min_eq_right (Nat.zero_le _)).symm)
      (by simp)
    rw [show (4 : UInt64).toNat = 4 from rfl, h2, hm, sum_below]; rfl

end Cada.Core.BlockTree
