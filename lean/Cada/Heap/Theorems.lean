-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Theorems.Placement
import Cada.Heap.Impl.Facts
import Cada.Pool.Theorems

/-!
# Region heap: theorems

Live allocations are inside the region and aligned; a request inside its class budget
succeeds; a refusal is true; and a bad free is refused and changes nothing. Everything here
follows from the block tree's and the pool's own theorems plus arithmetic on slot offsets.
-/

namespace Cada.Heap

theorem Span.Disjoint.symm {a b : Span} (h : a.Disjoint b) : b.Disjoint a := Or.symm h

/-! ## Arithmetic of a route -/

/-- A route is refused exactly for an alignment that is not a power of two or is
more than the region's own. -/
theorem route_refuses_iff (cfg : Config) (size align : Nat) (r : Refusal) :
    route cfg size align = .error r ↔
      (¬ ∃ j ≤ cfg.alignOrder, align = 2 ^ j) ∧ r = .badAlign := by
  unfold route
  split
  · rename_i h
    have : ∃ j ≤ cfg.alignOrder, align = 2 ^ j := ⟨_, h.2, h.1⟩
    simp only [this, not_true_eq_false, false_and, iff_false]
    split <;> simp
  · rename_i h
    have : ¬ ∃ j ≤ cfg.alignOrder, align = 2 ^ j := by
      rintro ⟨j, hj, rfl⟩
      exact h (by simp [Nat.log2_two_pow, hj])
    simp only [this, not_false_eq_true, true_and, Except.error.injEq, eq_comm]

/-! ## Geometry of the whole heap -/

/-- Every live allocation is inside one root of the region. -/
theorem live_inside {s : State} (hs : s.Invariant) {sp : Span} (h : sp ∈ s.live) :
    ∃ r ∈ s.config.region.roots, sp.Inside r := by
  obtain ⟨-, ht, hc, hp, hsl, -⟩ := hs
  have key : ∃ b ∈ s.tree.live, sp.Inside b := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨sl, hm, h⟩ := List.mem_flatMap.mp h
      exact ⟨sl.block, hp.symm.subset (List.mem_append_left _ (List.mem_map_of_mem hm)),
        (hsl _ hm).span_inside h⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      exact ⟨b, hp.symm.subset (List.mem_append_right _ hb), block_span_inside b⟩
  obtain ⟨b, hb, h1⟩ := key
  obtain ⟨-, ⟨r, hr, h2⟩, -⟩ := BlockTree.live_geometry ht hb
  rw [hc] at hr
  exact ⟨r, hr, Nat.le_trans h2.1 h1.1, Nat.le_trans h1.2 h2.2⟩

/-! ## Start -/

/-- With a valid configuration, start succeeds exactly when the reserved slabs
fit the region by size, largest first. -/
theorem start_ok_iff {cfg : Config} (hv : cfg.Valid) :
    (∃ s, start cfg = .ok s) ↔ BlockTree.Fits cfg.region cfg.reserve := by
  have hmin : ∀ d ∈ cfg.reserve, cfg.region.minOrder ≤ d.order := by
    intro d hd
    obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp hd
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr
    exact (hv.2 c (List.mem_range.mp hc)).1
  have h := BlockTree.place_ok_iff hv.1 cfg.reserve
  unfold start
  rw [ite_eq_left hv]
  constructor
  · rintro ⟨s, e⟩
    rcases hp : BlockTree.place cfg.region cfg.reserve with r | r
    · rw [hp] at e; cases e
    · exact (h.mp ⟨r, hp⟩).2
  · intro hf
    obtain ⟨⟨placed, tree⟩, hr⟩ := h.mpr ⟨hmin, hf⟩
    rw [hr]; exact ⟨_, rfl⟩

/-! ## Allocation -/

/-- A small request is refused only when no slab of its class has a free slot
and no block for a new slab exists, even after merging. -/
theorem alloc_small_refuses_iff {s : State} (hs : s.Invariant) {size align c : Nat}
    (hr : route s.config size align = .ok (.small c)) (r : Refusal) :
    alloc s size align = .error r ↔
      (∀ sl ∈ s.slabs, sl.cls = c → sl.pool.freeCount = 0) ∧
      (¬ ∃ b : Block, b.order = s.config.slabOrder c ∧ s.tree.Available b) ∧ r = .exhausted := by
  have hc := (route_small hr).1
  have hmin : s.tree.minOrder ≤ s.config.slabOrder c := by
    have h1 := (hs.1.2 c hc).1
    have h2 : s.tree.minOrder = s.config.region.minOrder :=
      congrArg BlockTree.Config.minOrder hs.2.2.1
    omega
  have hiff := BlockTree.take_ok_iff hs.2.1 (s.config.slabOrder c)
  unfold alloc
  rw [hr]
  dsimp only
  split
  · rename_i e
    simp only [reduceCtorEq, false_iff]
    rintro ⟨h, -⟩
    rw [takeSlot_none.mpr h] at e; cases e
  · rename_i e
    have h0 := takeSlot_none.mp e
    split
    · rename_i r' e'
      have : ¬ ∃ b : Block, b.order = s.config.slabOrder c ∧ s.tree.Available b := by
        intro h
        obtain ⟨b, t, e''⟩ := hiff.mpr ⟨hmin, h⟩
        rw [e''] at e'; cases e'
      simp only [Except.error.injEq]
      exact ⟨fun h => ⟨h0, this, h.symm⟩, fun h => h.2.2.symm⟩
    · rename_i b tree e'
      have havail := (hiff.mp ⟨b, tree, e'⟩).2
      split
      · simp only [reduceCtorEq, false_iff]
        exact fun h => h.2.1 havail
      · rename_i e''
        exfalso
        have h1 := takeSlot_none.mp e'' _ (List.mem_cons_self ..) rfl
        rw [(fresh_pool hs.1 hc b).2.1] at h1
        have := (hs.1.2 c hc).2.1
        omega

/-- A large request is refused only when no block of its order exists, even
after merging. -/
theorem alloc_large_refuses_iff {s : State} (hs : s.Invariant) {size align k : Nat}
    (hr : route s.config size align = .ok (.large k)) (r : Refusal) :
    alloc s size align = .error r ↔
      (¬ ∃ b : Block, b.order = k ∧ s.tree.Available b) ∧ r = .exhausted := by
  have hmin : s.tree.minOrder ≤ k := by
    have h1 := (route_large hr).1
    have h2 : s.tree.minOrder = s.config.region.minOrder :=
      congrArg BlockTree.Config.minOrder hs.2.2.1
    omega
  have hiff := BlockTree.take_ok_iff hs.2.1 k
  unfold alloc
  rw [hr]
  dsimp only
  split
  · rename_i r' e
    have : ¬ ∃ b : Block, b.order = k ∧ s.tree.Available b := by
      intro h
      obtain ⟨b, t, e'⟩ := hiff.mpr ⟨hmin, h⟩
      rw [e'] at e; cases e
    simp only [Except.error.injEq]
    exact ⟨fun h => ⟨this, h.symm⟩, fun h => h.2.symm⟩
  · rename_i b tree e
    simp only [reduceCtorEq, false_iff]
    exact fun h => h.1 (hiff.mp ⟨b, tree, e⟩).2

/-- The reserve covers the budget. -/
theorem budget_le_reserve {cfg : Config} (hv : cfg.Valid) {c : Nat} (hc : c < classCount) :
    cfg.budget c ≤ cfg.reserved c * cfg.slots c :=
  (roundUp_spec (n := cfg.budget c) (hv.2 c hc).2.1).1

/-- A request inside its class budget succeeds, whatever else is live. -/
theorem alloc_within_budget {s : State} (hs : s.Invariant) {size align c : Nat}
    (hr : route s.config size align = .ok (.small c))
    (hb : s.liveInClass c < s.config.budget c) :
    ∃ span s', alloc s size align = .ok (span, s') := by
  rcases h : alloc s size align with r | ⟨span, s'⟩
  · exfalso
    have hfull := ((alloc_small_refuses_iff hs hr r).mp h).1
    have hc := (route_small hr).1
    have key : ∀ slabs : List Slab, (∀ sl ∈ slabs, sl.Ok s.config) →
        (∀ sl ∈ slabs, sl.cls = c → sl.pool.freeCount = 0) →
        ((slabs.filter (·.cls = c)).map fun sl => sl.pool.liveCount).sum =
          slabs.countP (·.cls = c) * s.config.slots c := by
      intro slabs
      induction slabs with
      | nil => intro _ _; simp
      | cons sl rest ih =>
        intro h1 h2
        have h3 := ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
        by_cases hcl : sl.cls = c
        · have hok := h1 sl (List.mem_cons_self ..)
          have h4 := h2 sl (List.mem_cons_self ..) hcl
          have h5 := Pool.counts_conserved sl.pool
          have h6 := Pool.plain_never_retires hok.2.2.1 hok.2.2.2.1
          have h8 := Pool.plain_never_closes hok.2.2.1 hok.2.2.2.1
          have h7 := hok.2.2.2.2
          rw [hcl] at h7
          simp only [List.filter_cons, hcl, decide_true, ite_true, List.map_cons, List.sum_cons,
            List.countP_cons, h3, Nat.add_mul, Nat.one_mul]
          omega
        · simpa [List.filter_cons, List.countP_cons, hcl] using h3
    have h1 : s.liveInClass c = s.slabCount c * s.config.slots c := key s.slabs hs.2.2.2.2.1 hfull
    have h2 := Nat.mul_le_mul_right (s.config.slots c) (hs.2.2.2.2.2 c hc)
    have h3 := budget_le_reserve hs.1 hc
    omega
  · exact ⟨span, s', rfl⟩

/-! ## Free -/

/-- Free is accepted exactly for the first byte of a live allocation. -/
theorem free_accepts_iff {s : State} (hs : s.Invariant) (o : Nat) :
    (∃ s', free s o = .ok s') ↔ ∃ span ∈ s.live, span.offset = o := by
  have h := free_spec hs o
  constructor
  · rintro ⟨s', e⟩
    rw [e] at h
    obtain ⟨-, -, sp, h1, h2⟩ := h
    exact ⟨sp, h2.symm.subset (List.mem_cons_self ..), h1⟩
  · rintro ⟨sp, h1, h2⟩
    rcases e : free s o with r | s'
    · rw [e] at h; exact absurd h2 (h.2 sp h1)
    · exact ⟨s', rfl⟩

/-! ## What Lean's runtime needs -/

/-- For the sizes and alignment Lean's runtime asks for, the usable size is the
request rounded up to 8 bytes and nothing more. -/
theorem alloc_small_exact {s s' : State} {size : Nat} {span : Span}
    (hpos : 0 < size) (hmax : size ≤ smallMax) (h : alloc s size smallStep = .ok (span, s')) :
    span.size = roundUp size smallStep := by
  have hr : ∃ c, route s.config size smallStep = .ok (.small c) := by
    rcases hr : route s.config size smallStep with r | c | k
    · unfold alloc at h; rw [hr] at h; cases h
    · exact ⟨c, rfl⟩
    · exfalso
      unfold route at hr
      split at hr
      · dsimp only at hr
        split at hr
        · cases hr
        · rename_i hgt
          have : roundUp (max size 1) (max smallStep smallStep) ≤ smallMax := by
            rw [Nat.max_self, Nat.max_eq_left hpos]
            obtain ⟨-, ⟨q, hq⟩, h3⟩ := roundUp_spec (n := size) (a := smallStep) (by decide)
            unfold smallStep smallMax at *; omega
          exact hgt this
      · cases hr
  obtain ⟨c, hr⟩ := hr
  have h1 := (route_small hr).2.1
  rw [Nat.max_self, Nat.max_eq_left hpos] at h1
  have key : ∀ {t : State} {sp slabs}, takeSlot c t.slabs = some (sp, slabs) →
      sp.size = classSize c := by
    intro t sp slabs e
    obtain ⟨_, _, _, _, _, -, -, -, -, rfl⟩ := takeSlot_some e
    rfl
  rw [← h1]
  unfold alloc at h
  rw [hr] at h
  dsimp only at h
  split at h
  · rename_i e
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact key e
  · split at h
    · cases h
    · rename_i b tree _
      split at h
      · rename_i e
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact key (t := { s with slabs := .fresh s.config c b :: s.slabs }) e
      · cases h

/-- Offsets become addresses: with the region mapped as the configuration
promises, the address is aligned too. -/
theorem address_aligned {cfg : Config} {base size align offset : Nat} {r : Route}
    (hbase : 2 ^ cfg.alignOrder ∣ base) (hr : route cfg size align = .ok r)
    (ho : align ∣ offset) : align ∣ base + offset := by
  refine Nat.dvd_add (Nat.dvd_trans ?_ hbase) ho
  unfold route at hr
  split at hr
  · rename_i h; rw [h.1]; exact Nat.pow_dvd_pow 2 h.2
  · cases hr

/-! ## The interface -/

/-- A refused call changes nothing. -/
theorem exec_refused {s : State} {req : Request} {r : Refusal} (h : (exec s req).2 = .refused r) :
    (exec s req).1 = s := by
  cases req <;> simp only [exec] at h ⊢ <;> split <;> simp_all

end Cada.Heap

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (Slab State)

/-! ## Writes to one block's words -/

theorem live_disjoint {s : Cada.BlockTree.State} (hs : s.Invariant) {a b : Block}
    (ha : a ∈ s.live) (hb : b ∈ s.live) (hn : a ≠ b) : a.Disjoint b := by
  have hp := Cada.BlockTree.live_pairwise hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_trichotomy j k with h' | h' | h'
  · exact hp j k hj hk h'
  · subst h'; exact absurd rfl hn
  · exact (hp k j hk hj h').symm

end Cada.Core.Heap
