-- SPDX-License-Identifier: MIT
import Cada.Heap.Impl.Calls

/-!
# Region heap: the core meets its specification

`Stands h s` says that the heap `h` in memory stands for the specification's state
`s`. It is a relation because the memory does not record the order of slabs that no
answer depends on. Each theorem here says that a compiled call takes a heap that
stands for a state to one that stands for the state after the specification's step,
and gives the specification's answer: `alloc_eq`, `free_eq` and `usableSize_eq`.
`start_eq` is about the first state, and `run_eq` about any sequence of calls.
-/

namespace Cada.Heap

/-! ## Start -/

/-- A heap that starts is empty, satisfies the invariant, and keeps the
configuration it was given. -/
theorem start_spec {cfg : Config} {s : State} (h : start cfg = .ok s) :
    s.Invariant ∧ s.config = cfg ∧ s.live = [] := by
  unfold start at h
  split at h
  · rename_i hv
    split at h
    · cases h
    · rename_i placed tree e
      cases h
      obtain ⟨h1, h2, h3, h4, h5⟩ := BlockTree.place_spec e
      have hd : ∀ p ∈ placed, p.1.tag < classCount ∧ p.1.order = cfg.slabOrder p.1.tag := by
        intro p hp
        have := h1.subset (List.mem_map_of_mem hp)
        obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp this
        obtain ⟨-, hr⟩ := List.mem_replicate.mp hr
        rw [hr]; exact ⟨List.mem_range.mp hc, rfl⟩
      refine ⟨⟨hv, h3, h4, ?_, ?_, ?_⟩, rfl, ?_⟩
      · simpa [Slab.fresh, Function.comp_def] using h5
      · intro sl hsl
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsl
        obtain ⟨g1, g2⟩ := hd p hp
        exact ⟨g1, (h2 p hp).trans g2, (fresh_pool hv g1 p.2).1, rfl,
          by simp [Slab.fresh, Pool.State.capacity]⟩
      · intro c hc
        have e1 : (State.slabCount ⟨cfg, tree, placed.map fun (d, b) => .fresh cfg d.tag b, []⟩ c) =
            cfg.reserve.countP (·.tag = c) := by
          rw [← h1.countP_eq]
          simp [State.slabCount, List.countP_map, Function.comp_def, Slab.fresh]
        rw [e1]
        have hsub : (List.replicate (cfg.reserved c) (⟨c, cfg.slabOrder c⟩ : BlockTree.Demand)).Sublist
            cfg.reserve := List.sublist_flatten_of_mem
              (List.mem_map_of_mem (f := fun c => List.replicate (cfg.reserved c)
                (⟨c, cfg.slabOrder c⟩ : BlockTree.Demand)) (List.mem_range.mpr hc))
        have := hsub.countP_le (p := fun d => decide (d.tag = c))
        simpa [List.countP_replicate] using this
      · simp only [State.live, List.map_nil, List.append_nil, List.flatMap_eq_nil_iff]
        intro sl hsl
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsl
        exact spans_eq_nil (fresh_pool hv (hd p hp).1 p.2).2.2
  · cases h

end Cada.Heap

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (Slab State Config classSize)
open Cada.BlockTree (Demand takeAll)

/-! ## Start -/

/-- With its reserve in place, a heap that was started with none is the one asked for. -/
theorem Repr.rebudget {m : Mem} {e : Nat} {cfg : Config} {tree : Cada.BlockTree.State}
    {slabs : List Slab} (r : Repr m e ⟨bare cfg, tree, slabs, []⟩)
    (h : State.Invariant ⟨cfg, tree, slabs, []⟩) : Repr m e ⟨cfg, tree, slabs, []⟩ :=
  ⟨r.space, r.links, h, r.tree, r.align, fun c hc =>
    ⟨(r.cls c hc).order, (r.cls c hc).slots, (r.cls c hc).count, (r.cls c hc).list⟩, r.slab,
    r.large⟩

/-- A started heap is the specification's. The core refuses what the specification
does, pages under 512 bytes, an alignment over `2 ^ 63`, and too little memory. -/
theorem startHeap_spec (ao len : UInt64) (s : Fresh len) : let m := s.tree.mem
    let e := (treesEnd s.tree).toNat
    let cfg := configAt m e ao.toNat
    let m' := startHeap ao len s
    (m'.read 0 = 0 ∧ ∃ s', Cada.Heap.start cfg = .ok s' ∧ Repr m' e s' ∧ Reserves m' e s') ∨
    (m'.read 0 = 1 ∧ ¬ (cfg.Valid ∧ 9 ≤ cfg.region.minOrder ∧ cfg.alignOrder ≤ 63)) ∨
    (m'.read 0 = 6 ∧ len.toNat < heapWords e cfg.region.minOrder) ∨
    (m'.read 0 = 7 ∧ Cada.Heap.start cfg = .error .budgetsDoNotFit) := by
  intro m e cfg m'
  have hs : 5 < s.tree.mem.size := by have := s.tree.wf.table; omega
  have hmn : cfg.region.minOrder = (s.tree.mem.read 4).toNat := rfl
  by_cases h1 : 9 ≤ s.tree.mem.read 4 ∧ s.tree.mem.read 4 ≤ 63 ∧ ao ≤ 63
  rotate_left
  · have em : m' = status s.tree.mem (by omega) 1 := by
      simp only [m', startHeap, Mem.get_eq, UInt64.reduceToNat]; rw [dite_eq_right h1]
    rw [em]
    refine .inr (.inl ⟨read_status .., fun ⟨hv, h9, ha⟩ => h1 ⟨h9, ?_, ha⟩⟩)
    have h2 := hv.2 0 (by decide)
    have h3 := order_small (c := 0) (by decide) h2.2.2
    show (s.tree.mem.read 4).toNat ≤ 63
    have h4 : (s.tree.mem.read 4).toNat ≤ cfg.slabOrder 0 := h2.1
    omega
  by_cases h2 : FitsIn len (treesEnd s.tree) (s.tree.mem.read 4)
  rotate_left
  · have em : m' = status s.tree.mem (by omega) 6 := by
      simp only [m', startHeap, Mem.get_eq, UInt64.reduceToNat]; rw [dite_eq_left h1,
        dite_eq_right h2]
    rw [em]
    refine .inr (.inr (.inl ⟨read_status .., ?_⟩))
    have := mt (fitsIn_iff (e := treesEnd s.tree) h1.1 h1.2.1).mpr h2
    exact Nat.lt_of_not_le this
  have h3 := s.space h1.1 h1.2.1 h2
  have hq := emptyHeap_spec (ao := ao) h3 s.live h1.2.2
  rcases hq with ⟨h0, hv, r, hR⟩ | ⟨h0, hv⟩
  rotate_left
  · have em : m' = emptyHeap s.tree.mem (treesEnd s.tree) ao h3 := by
      simp only [m', startHeap, Mem.get_eq, UInt64.reduceToNat]
      rw [dite_eq_left h1, dite_eq_left h2, dite_eq_right (by rw [h0]; decide)]
    rw [em]
    exact .inr (.inl ⟨h0, fun x => hv x.1⟩)
  have ha : Above ⟨bare cfg, stateOf s.tree.mem, [], []⟩ (28 : UInt64).toNat :=
    fun _ h => (List.not_mem_nil h).elim
  have f := reserveAll_spec h0 r ha hR
  have hz := f.size
  have em : m' = if (reserveAll (emptyHeap s.tree.mem (treesEnd s.tree) ao h3) (treesEnd s.tree) 28
      ⟨h0, _, r, ha⟩).read 0 = 0 then reserveAll (emptyHeap s.tree.mem (treesEnd s.tree) ao h3)
        (treesEnd s.tree) 28 ⟨h0, _, r, ha⟩ else (reserveAll (emptyHeap s.tree.mem
          (treesEnd s.tree) ao h3) (treesEnd s.tree) 28 ⟨h0, _, r, ha⟩).set 0 7 hz := by
    simp only [m', startHeap, Mem.get_eq, UInt64.reduceToNat]
    rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h0]
  -- the order in which the specification places the reserve
  have hres : cfg.reserve = demandsOf (bare cfg) cfg.reserved 0 := by
    unfold Config.reserve demandsOf
    rw [show Cada.Heap.classCount = 512 from rfl, List.range_eq_range']; rfl
  have hord : ∀ d ∈ cfg.reserve, d.order ≤ 28 := by
    intro d hd
    obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp hd
    rw [(List.mem_replicate.mp hr).2]
    exact order_small (List.mem_range.mp hc) (hv.2 c (List.mem_range.mp hc)).2.2
  have hsort : (cfg.reserve.mergeSort fun a b => decide (b.order ≤ a.order)) =
      byOrder (demandsOf (bare cfg) cfg.reserved 0) 28 := by
    have hle : (cfg.reserve.mergeSort fun a b => decide (b.order ≤ a.order)).Pairwise
        fun a b => b.order ≤ a.order :=
      (List.pairwise_mergeSort (le := fun a b : Demand => decide (b.order ≤ a.order))
        (by simp; omega) (by simp; omega) _).imp fun h => by simpa using h
    have := byOrder_sorted 28 hle fun d h => hord d ((List.mergeSort_perm _ _).mem_iff.mp h)
    rw [byOrder_mergeSort] at this
    rw [← this, hres]
  have hst : Cada.BlockTree.start cfg.region = .ok (stateOf s.tree.mem) := by
    obtain ⟨c, h⟩ := s.fresh
    have : cfg.region = c := (Cada.BlockTree.start_spec h).2.1
    rw [this]; exact h
  have hstart : Cada.Heap.start cfg = match takeAll (stateOf s.tree.mem)
      (byOrder (demandsOf (bare cfg) cfg.reserved 0) 28) with
      | .error _ => .error .budgetsDoNotFit
      | .ok (placed, tree) => .ok ⟨cfg, tree, slabsOf cfg placed, []⟩ := by
    unfold Cada.Heap.start Cada.BlockTree.place
    rw [ite_eq_left hv, hst]
    simp only
    rw [hsort]
    rcases takeAll _ _ with x | ⟨placed, tree⟩ <;> rfl
  rw [em]
  rcases f with ⟨z0, kept, placed, tree, t, r'⟩ | ⟨z0, x, t⟩
  · rw [ite_eq_left z0]
    have t : takeAll (stateOf s.tree.mem) (byOrder (demandsOf (bare cfg) cfg.reserved 0) 28) =
      .ok (placed, tree) := t
    rw [t] at hstart
    refine .inl ⟨z0, _, hstart, ?_, fun c hc => ?_⟩
    · refine Repr.rebudget ?_ (Cada.Heap.start_spec hstart).1
      simpa [slabsOf, Slab.fresh, bare, Config.slots] using r'
    · rw [kept c 2 hc (by decide)]; exact hR c hc
  · rw [ite_eq_right z0]
    have t : takeAll (stateOf s.tree.mem) (byOrder (demandsOf (bare cfg) cfg.reserved 0) 28) =
      .error x := t
    rw [t] at hstart
    exact .inr (.inr (.inr ⟨by simp [Mem.read_set], hstart⟩))

end Cada.Core.Heap

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (State)

/-- The heap's words stand for this state of the specification. -/
def Heap.Stands (h : Heap) (s : State) : Prop :=
  Repr h.tree.mem (treesEnd h.tree).toNat s ∧ Reserves h.tree.mem (treesEnd h.tree).toNat s

theorem after_stands {m : Mem} {e : UInt64} {s : State}
    (r : Repr m e.toNat s ∧ Reserves m e.toNat s) (w : Wf m) :
    (⟨⟨m, w⟩, after_wf ⟨s, r⟩ w⟩ : Heap).Stands s := by
  unfold Heap.Stands
  simp only
  rw [end_same r.1]; exact r

end Cada.Core.Heap

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (State Config Request Reply)

/-- The configuration in the caller's words, with the region of the block tree. -/
noncomputable def configIn (ao len : UInt64) (s : Fresh len) : Config :=
  configAt s.tree.mem (treesEnd s.tree).toNat ao.toNat

/-- The words a heap over this region needs. -/
noncomputable def wordsOf {len : UInt64} (s : Fresh len) : Nat :=
  heapWords (treesEnd s.tree).toNat (s.tree.mem.read 4).toNat

/-! ## Start -/

/-- What starting a heap answers, and what it leaves. The core refuses only what the
specification does, what is over its limits, and what does not fit in memory. -/
theorem start_eq (ao len : UInt64) (s : Fresh len) :
    let cfg := configIn ao len s
    let m := start ao len s
    (m.read 0 = 0 ∧ ∃ h : Heap, h.tree.mem = m ∧ ∃ st, Cada.Heap.start cfg = .ok st ∧ h.Stands st) ∨
    (m.read 0 = 1 ∧ ¬ (cfg.Valid ∧ 9 ≤ cfg.region.minOrder ∧ cfg.alignOrder ≤ 63)) ∨
    (m.read 0 = 6 ∧ len.toNat < wordsOf s) ∨
    (m.read 0 = 7 ∧ Cada.Heap.start cfg = .error .budgetsDoNotFit) := by
  intro cfg m
  rcases startHeap_spec ao len s with ⟨h0, st, h1, h2⟩ | h
  · exact .inl ⟨h0, _, rfl, st, h1, after_stands h2 h2.1.space.tree⟩
  · exact .inr h

/-! ## Each call -/

theorem alloc_eq {h : Heap} {s : State} (hs : h.Stands s) (size align : UInt64) :
    let x := Cada.Heap.exec s (.alloc size.toNat align.toNat)
    (alloc h size align).Stands x.1 ∧ allocReply (alloc h size align).tree.mem = x.2 := by
  have a := allocMem_spec hs.1 size align
  exact ⟨after_stands (kept_of hs.1 hs.2 a.1 a.2.2) a.1.space.tree, a.2.1⟩

theorem free_eq {h : Heap} {s : State} (hs : h.Stands s) (off : UInt64) :
    let x := Cada.Heap.exec s (.free off.toNat)
    (free h off).Stands x.1 ∧ freeReply (free h off).tree.mem = x.2 := by
  have a := freeMem_spec hs.1 hs.2 off
  exact ⟨after_stands (kept_of hs.1 hs.2 a.1 a.2.2) a.1.space.tree, a.2.1⟩

theorem usableSize_eq {h : Heap} {s : State} (hs : h.Stands s) (off : UInt64) :
    let x := Cada.Heap.exec s (.usableSize off.toNat)
    (usableSize h off).Stands x.1 ∧ sizeReply (usableSize h off).tree.mem = x.2 := by
  have a := sizeMem_spec hs.1 off
  exact ⟨after_stands (kept_of hs.1 hs.2 a.1 a.2.2) a.1.space.tree, a.2.1⟩

/-! ## Any sequence of calls -/

/-- One call of the compiled interface, with the arguments it takes. -/
inductive Call where
  /-- `cada_heap_alloc`. -/
  | alloc (size align : UInt64)
  /-- `cada_heap_free`. -/
  | free (off : UInt64)
  /-- `cada_heap_usable_size`. -/
  | usableSize (off : UInt64)

/-- Runs a call. -/
noncomputable def Call.run (h : Heap) : Call → Heap
  | .alloc size align => Heap.alloc h size align
  | .free off => Heap.free h off
  | .usableSize off => Heap.usableSize h off

/-- The specification's request. -/
noncomputable def Call.request : Call → Request
  | .alloc size align => .alloc size.toNat align.toNat
  | .free off => .free off.toNat
  | .usableSize off => .usableSize off.toNat

/-- What a call answered. -/
noncomputable def Call.reply (h : Heap) : Call → Reply
  | .alloc .. => allocReply h.tree.mem
  | .free _ => freeReply h.tree.mem
  | .usableSize _ => sizeReply h.tree.mem

/-- Every call does what the specification's does. -/
theorem call_eq {h : Heap} {s : State} (hs : h.Stands s) (c : Call) :
    (c.run h).Stands (Cada.Heap.exec s c.request).1 ∧
      c.reply (c.run h) = (Cada.Heap.exec s c.request).2 := by
  cases c with
  | alloc size align => exact alloc_eq hs size align
  | free off => exact free_eq hs off
  | usableSize off => exact usableSize_eq hs off

/-- So does any sequence of calls. -/
theorem run_eq {h : Heap} {s : State} (hs : h.Stands s) (cs : List Call) :
    (cs.foldl Call.run h).Stands
      (cs.foldl (fun s c => (Cada.Heap.exec s c.request).1) s) := by
  induction cs generalizing h s with
  | nil => exact hs
  | cons c cs ih => exact ih (call_eq hs c).1

end Cada.Core.Heap
