-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Refinement.Steps
import Cada.Heap.Spec
import Cada.Pool.Refinement

/-!
# Region heap: facts about its specification that the code rests on

The code carries a proof that the heap in memory stands for a state that keeps the
invariant. So it needs what each step of the specification does to that invariant:
`takeSlot_spec`, `addSlab_spec`, `alloc_spec`, `free_spec` and `exec_invariant`. Live
allocations are disjoint, by `live_pairwise`.
-/

namespace Cada.Heap

/-! ## Arithmetic of a route -/

theorem roundUp_spec {n a : Nat} (ha : 0 < a) : n ≤ roundUp n a ∧ a ∣ roundUp n a ∧
    roundUp n a < n + a := by
  unfold roundUp
  have h1 := Nat.div_add_mod (n + a - 1) a
  have h2 := Nat.mod_lt (n + a - 1) ha
  rw [Nat.mul_comm] at h1
  exact ⟨by omega, Nat.dvd_mul_left .., by omega⟩

theorem le_two_pow_orderFor (n : Nat) : n ≤ 2 ^ orderFor n := by
  unfold orderFor
  split
  · omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

theorem classSize_pos (c : Nat) : 0 < classSize c := by unfold classSize smallStep; omega

/-- The class a small request lands in is exactly its rounded size, which is
large enough and a multiple of the alignment. -/
theorem route_small {cfg : Config} {size align c : Nat}
    (h : route cfg size align = .ok (.small c)) :
    c < classCount ∧ classSize c = roundUp (max size 1) (max align smallStep) ∧
      size ≤ classSize c ∧ align ∣ classSize c ∧ ∃ j ≤ cfg.alignOrder, align = 2 ^ j := by
  unfold route at h
  split at h
  · rename_i ha
    dsimp only at h
    split at h
    · rename_i hs
      simp only [Except.ok.injEq, Route.small.injEq] at h
      have hj : ∃ j ≤ cfg.alignOrder, align = 2 ^ j := ⟨_, ha.2, ha.1⟩
      obtain ⟨j, hj', rfl⟩ := hj
      have hpos := Nat.two_pow_pos j
      obtain ⟨h1, h2, -⟩ := roundUp_spec (n := max size 1) (a := max (2 ^ j) smallStep) (by omega)
      have h8 : smallStep ∣ max (2 ^ j) smallStep := by
        rcases Nat.lt_or_ge j 3 with h3 | h3
        · have : 2 ^ j ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.max_eq_right (by unfold smallStep; omega)]; exact Nat.dvd_refl _
        · have h4 : (2 : Nat) ^ 3 ∣ 2 ^ j := Nat.pow_dvd_pow 2 h3
          have h5 := Nat.le_of_dvd hpos h4
          rw [Nat.max_eq_left (by unfold smallStep; omega)]; exact h4
      have ha' : 2 ^ j ∣ max (2 ^ j) smallStep := by
        rcases Nat.lt_or_ge j 3 with h3 | h3
        · have : 2 ^ j ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.max_eq_right (by unfold smallStep; omega)]
          exact Nat.pow_dvd_pow (n := 3) 2 (by omega)
        · have h4 : (2 : Nat) ^ 3 ∣ 2 ^ j := Nat.pow_dvd_pow 2 h3
          have h5 := Nat.le_of_dvd hpos h4
          rw [Nat.max_eq_left (by unfold smallStep; omega)]; exact Nat.dvd_refl _
      have h8' := Nat.dvd_trans h8 h2
      have ha'' := Nat.dvd_trans ha' h2
      generalize roundUp (max size 1) (max (2 ^ j) smallStep) = r at *
      have hc : classSize c = r := by
        obtain ⟨q, rfl⟩ := h8'
        unfold classSize smallStep at *
        have : 0 < q := by omega
        rw [Nat.mul_div_cancel_left _ (by omega)] at h
        omega
      refine ⟨?_, hc, by omega, hc ▸ ha'', j, hj', rfl⟩
      unfold classSize smallStep smallMax classCount at *; omega
    · cases h
  · cases h

/-- A large request gets an order that is large enough, at least a page, and
aligned. -/
theorem route_large {cfg : Config} {size align k : Nat}
    (h : route cfg size align = .ok (.large k)) :
    cfg.region.minOrder ≤ k ∧ size ≤ 2 ^ k ∧ align ∣ 2 ^ k := by
  unfold route at h
  split at h
  · rename_i ha
    dsimp only at h
    split at h
    · cases h
    · simp only [Except.ok.injEq, Route.large.injEq] at h
      refine ⟨by omega, Nat.le_trans (le_two_pow_orderFor size)
        (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
      rw [ha.1]; exact Nat.pow_dvd_pow 2 (by omega)
  · cases h

/-! ## Slots as spans -/

theorem mem_spansFrom {z : Nat} {sp : Span} : ∀ {l : List Pool.Slot} {o : Nat},
    sp ∈ spansFrom o z l ↔ ∃ i g, l[i]? = some (.live g) ∧ sp = ⟨o + i * z, z⟩ := by
  intro l
  induction l with
  | nil => intro o; simp [spansFrom]
  | cons x rest ih =>
    intro o
    simp only [spansFrom, List.mem_append, ih]
    constructor
    · rintro (h | ⟨i, g, h, rfl⟩)
      · cases x <;> simp [Pool.Slot.isLive] at h
        rename_i g
        exact ⟨0, g, rfl, by simp [h]⟩
      · exact ⟨i + 1, g, by simpa using h, by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm z]⟩
    · rintro ⟨i, g, h, rfl⟩
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; simp [h, Pool.Slot.isLive]
      | succ i =>
        right
        exact ⟨i, g, by simpa using h, by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm z]⟩

theorem spansFrom_pairwise {z : Nat} : ∀ (l : List Pool.Slot) (o : Nat),
    (spansFrom o z l).Pairwise Span.Disjoint := by
  intro l
  induction l with
  | nil => intro o; simp [spansFrom]
  | cons x rest ih =>
    intro o
    unfold spansFrom
    refine List.pairwise_append.mpr ⟨by split <;> simp, ih _, fun a ha b hb => ?_⟩
    obtain ⟨i, g, -, rfl⟩ := mem_spansFrom.mp hb
    split at ha
    · simp only [List.mem_singleton] at ha
      subst ha
      left; simp only; omega
    · simp at ha

private theorem spansFrom_set {z : Nat} {x y : Pool.Slot} : ∀ {l : List Pool.Slot} {i o : Nat},
    l[i]? = some x →
    ((if x.isLive then [(⟨o + i * z, z⟩ : Span)] else []) ++ spansFrom o z (l.set i y)).Perm
      ((if y.isLive then [(⟨o + i * z, z⟩ : Span)] else []) ++ spansFrom o z l) := by
  intro l
  induction l with
  | nil => intro i o h; simp at h
  | cons a rest ih =>
    intro i o h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, spansFrom, Nat.zero_mul, Nat.add_zero, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have h1 := ih (o := o + z) h
      rw [show o + z + i * z = o + (i + 1) * z by rw [Nat.add_mul]; omega] at h1
      simp only [List.set_cons_succ, spansFrom, ← List.append_assoc]
      refine (List.perm_append_comm.append_right _).trans ?_
      refine List.Perm.trans ?_ (List.perm_append_comm.append_right _)
      simp only [List.append_assoc]
      exact h1.append_left _

/-- Taking a slot adds its span. -/
theorem spans_take {sl : Slab} {h : Pool.Handle} {pool : Pool.State}
    (e : Pool.take sl.pool = .ok (h, pool)) :
    Slab.spans { sl with pool } |>.Perm
      (⟨sl.block.offset + h.index * classSize sl.cls, classSize sl.cls⟩ :: sl.spans) := by
  obtain ⟨h1, -, rfl⟩ := Pool.take_ok e
  simpa [Slab.spans, Pool.Slot.isLive] using spansFrom_set (z := classSize sl.cls)
    (o := sl.block.offset) (y := .live h.generation) h1

/-- Releasing a slot removes its span. -/
theorem spans_release {sl : Slab} {i : Nat} {pool : Pool.State}
    (e : Pool.release sl.pool i = .ok pool) :
    sl.spans.Perm (⟨sl.block.offset + i * classSize sl.cls, classSize sl.cls⟩ ::
      Slab.spans { sl with pool }) := by
  obtain ⟨g, h1, rfl⟩ := Pool.release_ok e
  have hn : (sl.pool.kind.next g).isLive = false := by
    unfold Pool.Kind.next
    split
    · rfl
    · split <;> rfl
  have := spansFrom_set (z := classSize sl.cls) (o := sl.block.offset)
    (y := sl.pool.kind.next g) h1
  rw [hn] at this
  simpa [Slab.spans, Pool.Slot.isLive] using this.symm

theorem spans_eq_nil {sl : Slab} (h : sl.pool.liveCount = 0) : sl.spans = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro sp hsp
  obtain ⟨i, g, hg, -⟩ := mem_spansFrom.mp hsp
  exact absurd (List.countP_eq_zero.mp h _ (List.mem_of_getElem? hg)) (by simp [Pool.Slot.isLive])

theorem fresh_pool {cfg : Config} (hv : cfg.Valid) {c : Nat} (hc : c < classCount) (b : Block) :
    (Slab.fresh cfg c b).pool.Invariant ∧ (Slab.fresh cfg c b).pool.freeCount = cfg.slots c ∧
      (Slab.fresh cfg c b).pool.liveCount = 0 := by
  obtain ⟨-, h1, h2⟩ := hv.2 c hc
  have hs : Pool.start .plain (cfg.slots c) = .ok (Slab.fresh cfg c b).pool := by
    simp [Pool.start, h1, h2, Slab.fresh, Pool.Kind.last, Pool.generations]
  obtain ⟨g1, -, g3, g4⟩ := Pool.start_spec hs
  have := Pool.counts_conserved (Slab.fresh cfg c b).pool
  exact ⟨g1, g4, by omega⟩

theorem Slab.Ok.span_inside {cfg : Config} {sl : Slab} (h : sl.Ok cfg) {sp : Span}
    (hsp : sp ∈ sl.spans) : sp.Inside sl.block := by
  obtain ⟨i, g, hg, rfl⟩ := mem_spansFrom.mp hsp
  have hi : i < cfg.slots sl.cls := by
    rw [← h.2.2.2.2]; exact (List.getElem?_eq_some_iff.mp hg).1
  have h1 : (i + 1) * classSize sl.cls ≤ 2 ^ cfg.slabOrder sl.cls :=
    Nat.le_trans (Nat.mul_le_mul_right _ hi) (Nat.div_mul_le_self _ _)
  rw [Nat.add_mul, Nat.one_mul] at h1
  refine ⟨Nat.le_add_right .., ?_⟩
  simp only [Block.stop, Block.size, h.2.1]; omega

/-! ## Geometry of the whole heap -/

theorem Span.Inside.disjoint {a b : Span} {x y : Block} (ha : a.Inside x) (hb : b.Inside y)
    (h : x.Disjoint y) : a.Disjoint b := by
  unfold Span.Inside Block.Disjoint Span.Disjoint at *; omega

theorem block_span_inside (b : Block) : Span.Inside ⟨b.offset, b.size⟩ b :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- Live allocations are pairwise disjoint. -/
theorem live_pairwise {s : State} (hs : s.Invariant) : s.live.Pairwise Span.Disjoint := by
  obtain ⟨-, ht, -, hp, hsl, -⟩ := hs
  have hb := (hp.pairwise_iff Block.Disjoint.symm).mp (BlockTree.live_pairwise ht)
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp hb
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun sl _ => spansFrom_pairwise _ _, ?_⟩
    exact (List.pairwise_map.mp h1).imp_of_mem fun ha hb hab x hx y hy =>
      ((hsl _ ha).span_inside hx).disjoint ((hsl _ hb).span_inside hy) hab
  · exact List.pairwise_map.mpr (h2.imp fun hab =>
      (block_span_inside _).disjoint (block_span_inside _) hab)
  · intro a ha b hb
    obtain ⟨sl, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact ((hsl _ hm).span_inside ha).disjoint (block_span_inside _)
      (h3 _ (List.mem_map_of_mem hm) _ hx)

theorem live_pos {s : State} {sp : Span} (h : sp ∈ s.live) : 0 < sp.size := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨sl, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨i, g, -, rfl⟩ := mem_spansFrom.mp h
    exact classSize_pos _
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    exact b.size_pos

/-- An offset names at most one live allocation. -/
theorem live_unique {s : State} (hs : s.Invariant) {a b : Span} (ha : a ∈ s.live)
    (hb : b ∈ s.live) (h : a.offset = b.offset) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hp := List.pairwise_iff_getElem.mp (live_pairwise hs)
  have h1 := live_pos ha
  have h2 := live_pos hb
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have := hp i j hi hj hij; unfold Span.Disjoint at this; omega
  · subst hij; rfl
  · have := hp j i hj hi hij; unfold Span.Disjoint at this; omega

/-! ## Taking a slot -/

theorem takeSlot_some {c : Nat} {span : Span} : ∀ {slabs slabs' : List Slab},
    takeSlot c slabs = some (span, slabs') →
    ∃ pre sl post h pool, slabs = pre ++ sl :: post ∧ slabs' = pre ++ { sl with pool } :: post ∧
      sl.cls = c ∧ Pool.take sl.pool = .ok (h, pool) ∧
      span = ⟨sl.block.offset + h.index * classSize c, classSize c⟩ := by
  intro slabs
  induction slabs with
  | nil => intro slabs' h; simp [takeSlot] at h
  | cons sl rest ih =>
    intro slabs' h
    unfold takeSlot at h
    split at h
    · rename_i hd pool e
      split at e
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], sl, rest, hd, pool, rfl, rfl, hc, e, rfl⟩
      · cases e
    · obtain ⟨⟨sp, slabs''⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨pre, sl', post, hd, pool, rfl, rfl, h3⟩ := ih h1
      exact ⟨sl :: pre, sl', post, hd, pool, rfl, rfl, h3⟩

theorem takeSlot_none {c : Nat} : ∀ {slabs : List Slab},
    takeSlot c slabs = none ↔ ∀ sl ∈ slabs, sl.cls = c → sl.pool.freeCount = 0 := by
  intro slabs
  induction slabs with
  | nil => simp [takeSlot]
  | cons sl rest ih =>
    unfold takeSlot
    split
    · rename_i hd pool e
      split at e
      · rename_i hc
        simp only [reduceCtorEq, false_iff]
        intro h
        have := (Pool.take_refuses_iff sl.pool .exhausted).mpr ⟨h sl (List.mem_cons_self ..) hc, rfl⟩
        rw [this] at e; cases e
      · cases e
    · rename_i r e
      simp only [Option.map_eq_none_iff, ih, List.mem_cons, forall_eq_or_imp]
      refine ⟨fun h => ⟨fun hc => ?_, h⟩, fun h => h.2⟩
      rw [ite_eq_left hc] at e
      exact ((Pool.take_refuses_iff _ _).mp e).1

/-- Taking a slot keeps the invariant and adds one allocation. -/
theorem takeSlot_spec {s : State} (hs : s.Invariant) {c : Nat} {span : Span} {slabs : List Slab}
    (h : takeSlot c s.slabs = some (span, slabs)) :
    State.Invariant { s with slabs } ∧ (State.live { s with slabs }).Perm (span :: s.live) ∧
      span.size = classSize c ∧
      ∃ i, ∃ b : Block, b.Aligned ∧ b.order = s.config.slabOrder c ∧
        span.offset = b.offset + i * classSize c := by
  obtain ⟨pre, sl, post, hd, pool, h1, rfl, rfl, e, rfl⟩ := takeSlot_some h
  obtain ⟨hv, ht, hc, hp, hsl, hr⟩ := hs
  have hm : sl ∈ s.slabs := by rw [h1]; simp
  have hok := hsl sl hm
  have hstep := Pool.take_step e
  refine ⟨⟨hv, ht, hc, ?_, ?_, ?_⟩, ?_, rfl, hd.index, sl.block, ?_, hok.2.1, rfl⟩
  · simpa [h1] using hp
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hsl x (by rw [h1]; simp [hx])
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hok.1, hok.2.1, (hstep.2 hok.2.2.1).1, hstep.1.1.trans hok.2.2.2.1,
          hstep.1.2.1.trans hok.2.2.2.2⟩
      · exact hsl x (by rw [h1]; simp [hx])
  · intro c hc
    have := hr c hc
    simpa [State.slabCount, h1, List.countP_cons] using this
  · have := spans_take e
    simp only [State.live, h1, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    refine ((this.append_right _).append_left _).trans ?_
    simp only [List.cons_append]
    exact List.perm_middle
  · exact (BlockTree.live_geometry ht (hp.symm.subset
      (List.mem_append_left _ (List.mem_map_of_mem hm)))).1

/-- A new slab keeps the invariant and adds no allocation. -/
theorem addSlab_spec {s : State} (hs : s.Invariant) {c : Nat} (hc : c < classCount) {b : Block}
    {tree : BlockTree.State} (h : BlockTree.take s.tree (s.config.slabOrder c) = .ok (b, tree)) :
    State.Invariant { s with tree, slabs := .fresh s.config c b :: s.slabs } ∧
      State.live { s with tree, slabs := .fresh s.config c b :: s.slabs } = s.live := by
  obtain ⟨hv, ht, hcfg, hp, hsl, hr⟩ := hs
  have hspec := BlockTree.take_spec ht (s.config.slabOrder c)
  rw [h] at hspec
  obtain ⟨-, h2, -, h3, h4, h5⟩ := hspec
  have hf := fresh_pool hv hc b
  refine ⟨⟨hv, h3, h4.trans hcfg, ?_, ?_, ?_⟩, ?_⟩
  · exact h5.trans (hp.cons b)
  · intro sl hsl'
    rcases List.mem_cons.mp hsl' with rfl | hsl'
    · exact ⟨hc, h2, hf.1, rfl, by simp [Slab.fresh, Pool.State.capacity]⟩
    · exact hsl sl hsl'
  · intro c' hc'
    have := hr c' hc'
    simp only [State.slabCount, List.countP_cons] at this ⊢; omega
  · simp [State.live, spans_eq_nil hf.2.2]

/-! ## Allocation -/

/-- What a successful allocation returns and does. That the new span is inside
the region and clear of every other one follows from `live_inside` and
`live_pairwise` on the new state. -/
theorem alloc_spec {s s' : State} (hs : s.Invariant) {size align : Nat} {span : Span}
    (h : alloc s size align = .ok (span, s')) :
    s'.Invariant ∧ s'.config = s.config ∧ s'.live.Perm (span :: s.live) ∧
      size ≤ span.size ∧ align ∣ span.offset := by
  have small : ∀ {c : Nat}, route s.config size align = .ok (.small c) → ∀ {t : State},
      t.config = s.config → t.Invariant → ∀ {span slabs}, takeSlot c t.slabs = some (span, slabs) →
      State.Invariant { t with slabs } ∧ (State.live { t with slabs }).Perm (span :: t.live) ∧
        size ≤ span.size ∧ align ∣ span.offset := by
    intro c hr t htc ht span slabs hsl
    obtain ⟨g1, -, g3, g4, j, -, g5⟩ := route_small hr
    obtain ⟨k1, k2, k3, i, b, k4, k5, k6⟩ := takeSlot_spec ht hsl
    refine ⟨k1, k2, k3 ▸ g3, ?_⟩
    rw [k6]
    refine Nat.dvd_add ?_ (Nat.dvd_trans g4 (Nat.dvd_mul_left ..))
    have hslots := (ht.1.2 c g1).2.1
    have hle : classSize c ≤ 2 ^ t.config.slabOrder c := by
      refine Nat.le_of_not_lt fun hlt => ?_
      rw [Config.slots, Nat.div_eq_of_lt hlt] at hslots; omega
    have hal := Nat.le_trans (Nat.le_of_dvd (classSize_pos c) g4) hle
    have hdvd : align ∣ 2 ^ t.config.slabOrder c := by
      rw [g5] at hal ⊢
      exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by omega)).mp hal)
    refine Nat.dvd_trans hdvd ?_
    rw [← k5]; exact Nat.dvd_of_mod_eq_zero k4
  unfold alloc at h
  split at h
  · cases h
  · rename_i c hr
    split at h
    · rename_i sp slabs hsl
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := small hr rfl hs hsl
      exact ⟨h1, rfl, h2, h3⟩
    · split at h
      · cases h
      · rename_i b tree ht
        split at h
        · rename_i sp slabs hsl
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨g1, g2⟩ := addSlab_spec hs (route_small hr).1 ht
          obtain ⟨h1, h2, h3⟩ := small hr (t := { s with tree, slabs := _ }) rfl g1 hsl
          exact ⟨h1, rfl, g2 ▸ h2, h3⟩
        · cases h
  · rename_i k hr
    split at h
    · cases h
    · rename_i b tree ht
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨-, g2, g3⟩ := route_large hr
      obtain ⟨hv, hti, hcfg, hp, hsl, hrs⟩ := hs
      have hspec := BlockTree.take_spec hti k
      rw [ht] at hspec
      obtain ⟨-, h2, h2', h3, h4, h5⟩ := hspec
      refine ⟨⟨hv, h3, h4.trans hcfg, ?_, hsl, hrs⟩, rfl, ?_, ?_, ?_⟩
      · exact h5.trans ((hp.cons b).trans List.perm_middle.symm)
      · simp only [State.live, List.map_cons]; exact List.perm_middle
      · simpa [Block.size, h2] using g2
      · refine Nat.dvd_trans g3 ?_
        rw [← h2]; exact Nat.dvd_of_mod_eq_zero h2'.1

/-! ## Free -/

theorem Slab.free_some {sl sl' : Slab} {o : Nat} (h : sl.free o = some sl') :
    ∃ pool, sl' = { sl with pool } ∧
      Pool.release sl.pool ((o - sl.block.offset) / classSize sl.cls) = .ok pool ∧
      sl.block.offset + (o - sl.block.offset) / classSize sl.cls * classSize sl.cls = o := by
  unfold Slab.free at h
  split at h
  · rename_i hc
    split at h
    · rename_i pool e
      cases h
      refine ⟨pool, rfl, e, ?_⟩
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hc.2)]; omega
    · cases h
  · cases h

theorem Slab.free_none {sl : Slab} {o : Nat} (h : sl.free o = none) :
    ∀ sp ∈ sl.spans, sp.offset ≠ o := by
  rintro sp hsp rfl
  obtain ⟨i, g, hg, rfl⟩ := mem_spansFrom.mp hsp
  obtain ⟨pool, hp⟩ := (Pool.release_accepts_iff sl.pool i).mpr ⟨g, hg⟩
  unfold Slab.free at h
  rw [ite_eq_left ⟨Nat.le_add_right .., by simp⟩] at h
  simp only [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (classSize_pos sl.cls), hp] at h
  cases h

theorem freeSlot_some {o : Nat} {sl' : Slab} : ∀ {slabs others : List Slab},
    freeSlot o slabs = some (sl', others) →
    ∃ sl, slabs.Perm (sl :: others) ∧ sl.free o = some sl' := by
  intro slabs
  induction slabs with
  | nil => intro others h; simp [freeSlot] at h
  | cons sl rest ih =>
    intro others h
    unfold freeSlot at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨sl, List.Perm.refl _, hx⟩
    · obtain ⟨⟨x, o'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨y, h3, h4⟩ := ih h1
      exact ⟨y, (h3.cons sl).trans (List.Perm.swap ..), h4⟩

theorem freeSlot_none {o : Nat} : ∀ {slabs : List Slab}, freeSlot o slabs = none →
    ∀ sl ∈ slabs, sl.free o = none := by
  intro slabs
  induction slabs with
  | nil => simp
  | cons sl rest ih =>
    intro h
    unfold freeSlot at h
    split at h
    · cases h
    · rename_i hn
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hn
      · exact ih (Option.map_eq_none_iff.mp h) x hx

/-- What a free does: accepted, it removes exactly the allocation that starts at
the offset; refused, there was none. -/
theorem free_spec {s : State} (hs : s.Invariant) (o : Nat) :
    match free s o with
    | .ok s' => s'.Invariant ∧ s'.config = s.config ∧
        ∃ span, span.offset = o ∧ s.live.Perm (span :: s'.live)
    | .error r => r = .notLive ∧ ∀ span ∈ s.live, span.offset ≠ o := by
  obtain ⟨hv, ht, hcfg, hp, hsl, hr⟩ := hs
  have give : ∀ {b : Block} {l : List Block}, s.tree.live.Perm (b :: l) →
      ∃ tree, BlockTree.release s.tree b = .ok tree ∧ tree.Invariant ∧
        tree.config = s.config.region ∧ tree.live.Perm l := by
    intro b l hb
    obtain ⟨tree, e⟩ := (BlockTree.release_accepts_iff ht b).mpr
      (hb.symm.subset (List.mem_cons_self ..))
    obtain ⟨h1, h2, h3⟩ := BlockTree.commit_spec ht e
    exact ⟨tree, e, h1, h2.trans hcfg, (h3.1.symm.trans hb).cons_inv⟩
  rcases e : freeSlot o s.slabs with _ | ⟨sl', others⟩
  case some =>
    obtain ⟨sl, hperm, hf⟩ := freeSlot_some e
    obtain ⟨pool, rfl, hrel, hoff⟩ := Slab.free_some hf
    have hm : sl ∈ s.slabs := hperm.symm.subset (List.mem_cons_self ..)
    have hoth : ∀ x ∈ others, x.Ok s.config :=
      fun x hx => hsl x (hperm.symm.subset (List.mem_cons_of_mem _ hx))
    have hok := hsl sl hm
    have hstep := Pool.release_step hrel
    have hspans := spans_release hrel
    rw [hoff] at hspans
    have hlive : s.live.Perm (⟨o, classSize sl.cls⟩ :: (Slab.spans { sl with pool } ++
        (others.flatMap Slab.spans ++ s.large.map fun b => ⟨b.offset, b.size⟩))) := by
      have h1 : (s.slabs.flatMap Slab.spans).Perm (sl.spans ++ others.flatMap Slab.spans) := by
        simpa using hperm.flatMap_right Slab.spans
      have h2 := (h1.trans (hspans.append_right _)).append_right
        (s.large.map fun b => (⟨b.offset, b.size⟩ : Span))
      simpa [State.live] using h2
    have hblocks : s.tree.live.Perm (sl.block :: (others.map (·.block) ++ s.large)) := by
      refine hp.trans ?_
      simpa using (hperm.map (·.block)).append_right s.large
    have hcount : ∀ c, s.slabCount c = others.countP (·.cls = c) + if sl.cls = c then 1 else 0 := by
      intro c
      unfold State.slabCount
      rw [hperm.countP_eq, List.countP_cons]
      simp
    by_cases hd : pool.liveCount = 0 ∧ s.config.reserved sl.cls < s.slabCount sl.cls
    · obtain ⟨tree, e', g1, g2, g3⟩ := give hblocks
      have hfree : free s o = .ok { s with tree, slabs := others } := by
        unfold free; simp only [e, hd, and_self, ite_true, e']
      rw [hfree]
      refine ⟨⟨hv, g1, g2, g3, hoth, fun c hc => ?_⟩, rfl, ⟨o, classSize sl.cls⟩, rfl, ?_⟩
      · have h1 := hr c hc
        have h2 := hcount c
        have h3 := hd.2
        change s.config.reserved c ≤ others.countP (·.cls = c)
        split at h2
        · rename_i heq; subst heq; omega
        · omega
      · rw [spans_eq_nil hd.1] at hlive
        simpa [State.live] using hlive
    · have hfree : free s o = .ok { s with slabs := { sl with pool } :: others } := by
        unfold free; simp only [e, ite_eq_right hd]
      rw [hfree]
      refine ⟨⟨hv, ht, hcfg, by simpa using hblocks, ?_, fun c hc => ?_⟩, rfl,
        ⟨o, classSize sl.cls⟩, rfl, by simpa [State.live] using hlive⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hok.1, hok.2.1, hstep.2 hok.2.2.1, hstep.1.1.trans hok.2.2.2.1,
            hstep.1.2.1.trans hok.2.2.2.2⟩
        · exact hoth x hx
      · have h1 := hr c hc
        rw [hcount c] at h1
        simpa [State.slabCount, List.countP_cons] using h1
  case none =>
    have hsmall : ∀ span ∈ s.slabs.flatMap Slab.spans, span.offset ≠ o := by
      intro sp hsp
      obtain ⟨sl, hm, hsp⟩ := List.mem_flatMap.mp hsp
      exact Slab.free_none (freeSlot_none e sl hm) sp hsp
    rcases hfind : s.large.find? (·.offset = o) with _ | b
    · have hfree : free s o = .error .notLive := by unfold free; simp only [e, hfind]
      rw [hfree]
      refine ⟨rfl, fun sp hsp => ?_⟩
      rcases List.mem_append.mp hsp with hsp | hsp
      · exact hsmall sp hsp
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hsp
        simpa using List.find?_eq_none.mp hfind b hb
    · have hb := List.mem_of_find?_eq_some hfind
      have hbo : b.offset = o := by simpa using List.find?_some hfind
      have hlp := List.perm_cons_erase hb
      obtain ⟨tree, e', g1, g2, g3⟩ := give (b := b) (l := s.slabs.map (·.block) ++ s.large.erase b)
        (hp.trans ((hlp.append_left _).trans List.perm_middle))
      have hfree : free s o = .ok { s with tree, large := s.large.erase b } := by
        unfold free; simp only [e, hfind, e']
      rw [hfree]
      refine ⟨⟨hv, g1, g2, g3, hsl, hr⟩, rfl, ⟨b.offset, b.size⟩, hbo, ?_⟩
      simp only [State.live]
      refine ((hlp.map _).append_left _).trans ?_
      simp only [List.map_cons]
      exact List.perm_middle

/-- The usable size is the size of the allocation that starts there. -/
theorem usableSize_ok_iff {s : State} (hs : s.Invariant) (o n : Nat) :
    usableSize s o = .ok n ↔ (⟨o, n⟩ : Span) ∈ s.live := by
  unfold usableSize
  split
  · rename_i sp hf
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : sp.offset = o := by simpa using List.find?_some hf
    simp only [Except.ok.injEq]
    constructor
    · rintro rfl; rw [← h2]; exact h1
    · intro h; rw [live_unique hs h1 h h2]
  · rename_i hf
    simp only [reduceCtorEq, false_iff]
    intro h
    simpa using List.find?_eq_none.mp hf _ h

/-! ## The interface -/

/-- No call, valid or not, can break the invariant or alter the
configuration. -/
theorem exec_invariant {s : State} (hs : s.Invariant) (req : Request) :
    (exec s req).1.Invariant ∧ (exec s req).1.config = s.config := by
  cases req with
  | alloc size align =>
    rcases e : alloc s size align with r | ⟨sp, s'⟩
    · simpa [exec, e] using hs
    · have := alloc_spec hs e
      simpa [exec, e] using ⟨this.1, this.2.1⟩
  | free o =>
    have := free_spec hs o
    rcases e : free s o with r | s'
    · simpa [exec, e] using hs
    · rw [e] at this
      simpa [exec, e] using ⟨this.1, this.2.1⟩
  | usableSize o => rcases e : usableSize s o with r | n <;> simpa [exec, e] using hs

end Cada.Heap
