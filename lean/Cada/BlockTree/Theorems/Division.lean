-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Theorems.Admission

/-!
# Every block there is, and what a list of demands needs

`blocks_nested`: any two blocks are nested or share no byte. `splits_perm`: the number of
splits does not depend on the order of the demands. `splits_isOk`: `splits` has an answer
exactly when no merge is needed.
-/

namespace Cada.BlockTree

namespace Tree

theorem leaves_length (t : Tree) : ∀ {base o : Nat},
    (t.liveBlocks base o).length + (t.freeBlocks base o).length = t.nodes + 1 := by
  induction t with
  | free | live => intros; rfl
  | node l u ihl ihu =>
    intro base o
    have h1 := ihl (base := base) (o := o - 1)
    have h2 := ihu (base := base + 2 ^ (o - 1)) (o := o - 1)
    simp only [liveBlocks, freeBlocks, List.length_append, nodes]; omega

theorem leaf_mem_blocks (t : Tree) : ∀ {base o : Nat} {b : Block},
    b ∈ t.liveBlocks base o ∨ b ∈ t.freeBlocks base o → b ∈ t.blocks base o := by
  induction t with
  | free | live => intro base o b h; simpa [liveBlocks, freeBlocks, blocks] using h
  | node l u ihl ihu =>
    intro base o b h
    simp only [liveBlocks, freeBlocks, List.mem_append] at h
    refine List.mem_cons_of_mem _ (List.mem_append.mpr ?_)
    rcases h with (h | h) | (h | h)
    · exact .inl (ihl (.inl h))
    · exact .inr (ihu (.inl h))
    · exact .inl (ihl (.inr h))
    · exact .inr (ihu (.inr h))

theorem blocks_within {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    2 ^ o ∣ base → ∀ b ∈ t.blocks base o, Within m base o b := by
  induction t with
  | free | live =>
    intro base o hw hd b hb
    rw [List.mem_singleton.mp hb]
    exact ⟨Nat.le_refl _, Nat.le_refl _, hd, hw, Nat.le_refl _⟩
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩ hd b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨Nat.le_refl _, Nat.le_refl _, hd, Nat.le_of_lt ho, Nat.le_refl _⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact (ihl hl (two_pow_dvd_pred hd) b hb).lower (by omega)
      · exact (ihu hu (dvd_upper hd) b hb).upper (by omega)

end Tree

/-- Of two blocks of a tree, listed in this order, the second is a smaller part of the
first or shares no byte with it. -/
def Block.Nested (a b : Block) : Prop := (b.Inside a ∧ b.order < a.order) ∨ a.Disjoint b

namespace Tree

theorem blocks_nested {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    2 ^ o ∣ base → (t.blocks base o).Pairwise Block.Nested := by
  induction t with
  | free | live => intros; exact List.pairwise_singleton ..
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩ hd
    have hdl := two_pow_dvd_pred hd
    have hdu := dvd_upper hd
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_,
      List.pairwise_append.mpr ⟨ihl hl hdl, ihu hu hdu, fun a ha b hb => ?_⟩⟩
    · rcases List.mem_append.mp hb with hb | hb
      · have h := blocks_within l hl hdl b hb
        have := h.2.2.2.2
        have h := h.lower (o := o) (by omega)
        exact .inl ⟨⟨h.1, h.2.1⟩, by simp only; omega⟩
      · have h := blocks_within u hu hdu b hb
        have := h.2.2.2.2
        have h := h.upper (o := o) (by omega)
        exact .inl ⟨⟨h.1, h.2.1⟩, by simp only; omega⟩
    · exact .inr (halves_disjoint (blocks_within l hl hdl a ha) (blocks_within u hu hdu b hb))

end Tree

/-! ## Every block there is -/

/-- A tree that nobody has divided has its roots for blocks, and no other. -/
theorem started_blocks {c : Config} {tree : State}
    (h : start c = .ok tree) : tree.nodes = 0 ∧ tree.roots.length = c.roots.length := by
  unfold start at h
  split at h
  · cases h
    simp only [State.nodes, List.map_map, List.length_map, and_true]
    induction c.roots with
    | nil => rfl
    | cons _ _ ih => simpa [Tree.nodes] using ih
  · cases h

/-- The blocks that are not divided. -/
theorem leaves_length (s : State) :
    s.live.length + s.free.length = s.nodes + s.roots.length := by
  unfold State.live State.free State.nodes
  induction s.roots with
  | nil => rfl
  | cons p rest ih =>
    simp only at ih
    have := Tree.leaves_length p.2 (base := p.1.offset) (o := p.1.order)
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      List.length_cons]; omega

theorem mem_blocks {s : State} {b : Block} :
    b ∈ s.blocks ↔ ∃ p ∈ s.roots, b ∈ p.2.blocks p.1.offset p.1.order := by
  simp [State.blocks, List.mem_flatMap]

/-- The live and the free blocks are among them. -/
theorem leaf_mem_blocks {s : State} {b : Block} (h : b ∈ s.live ∨ b ∈ s.free) :
    b ∈ s.blocks := by
  rcases h with h | h
  · obtain ⟨p, hp, h⟩ := mem_live.mp h
    exact mem_blocks.mpr ⟨p, hp, Tree.leaf_mem_blocks _ (.inl h)⟩
  · obtain ⟨p, hp, h⟩ := mem_free.mp h
    exact mem_blocks.mpr ⟨p, hp, Tree.leaf_mem_blocks _ (.inr h)⟩

/-- Every block is aligned, inside a root and at least the smallest size. -/
theorem blocks_geometry {s : State} (hs : s.Invariant) {b : Block} (hb : b ∈ s.blocks) :
    b.Aligned ∧ (∃ r ∈ s.config.roots, b.Inside r) ∧ s.minOrder ≤ b.order := by
  obtain ⟨p, hp, hb⟩ := mem_blocks.mp hb
  have h := Tree.blocks_within p.2 (hs.root hp).1 (hs.root hp).2 b hb
  exact ⟨Nat.mod_eq_zero_of_dvd h.2.2.1, ⟨p.1, List.mem_map_of_mem hp, h.1, h.2.1⟩, h.2.2.2.1⟩

/-- Of any two blocks one is a smaller part of the other, or they share no byte. In
particular none is listed twice. -/
theorem blocks_nested {s : State} (hs : s.Invariant) : s.blocks.Pairwise Block.Nested := by
  have key : ∀ rs : List (Block × Tree), (∀ q ∈ rs, q.2.WellFormed s.minOrder q.1.order ∧
      2 ^ q.1.order ∣ q.1.offset) → rs.Pairwise (fun a b => a.1.Disjoint b.1) →
      (rs.flatMap fun (r, t) => t.blocks r.offset r.order).Pairwise Block.Nested := by
    intro rs
    induction rs with
    | nil => intros; exact .nil
    | cons q rest ih =>
      intro hw hp
      obtain ⟨hq, hrest⟩ := List.pairwise_cons.mp hp
      have hwq := hw q (List.mem_cons_self ..)
      rw [List.flatMap_cons]
      refine List.pairwise_append.mpr ⟨Tree.blocks_nested q.2 hwq.1 hwq.2,
        ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hrest, fun a ha b hb => .inr ?_⟩
      obtain ⟨p, hp, hb⟩ := List.mem_flatMap.mp hb
      have hwp := hw p (List.mem_cons_of_mem _ hp)
      have h1 := Tree.blocks_within q.2 hwq.1 hwq.2 a ha
      have h2 := Tree.blocks_within p.2 hwp.1 hwp.2 b hb
      exact (Block.Disjoint.mono ⟨h1.1, h1.2.1⟩
        (Block.Disjoint.mono ⟨h2.1, h2.2.1⟩ (hq p hp).symm).symm)
  exact key s.roots (fun q hq => hs.root hq) (roots_pairwise hs)

/-! ## What a list of demands needs -/

/-- The order of the list does not matter. -/
theorem splits_perm {s : State} {as bs : List Demand} (h : as.Perm bs) :
    splits s as = splits s bs := by
  have hd : ∀ k, demandsOf as k = demandsOf bs k := fun k => (h.map _).count_eq k
  have hS : ∀ k, splitsAt s as k = splitsAt s bs k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [splitsAt, hd, ih]
  have ht : topOrder s as = topOrder s bs :=
    h.foldr_eq' (fun x _ y _ z => by omega) _
  have hf : splitsAt s as = splitsAt s bs := funext hS
  unfold splits
  rw [h.any_eq, ht, hf]

/-! ## Splits and yes or no -/

/-- Bytes in the free blocks of order at least `k`, as divided at present. -/
noncomputable def State.freeBytes (s : State) (k : Nat) : Nat := bytes (s.free.filter (k ≤ ·.order))

/-- Bytes in the blocks of these orders, of order `k` or more. -/
noncomputable def orderBytes (os : List Nat) (k : Nat) : Nat := ((os.filter (k ≤ ·)).map (2 ^ ·)).sum

theorem orderBytes_step (os : List Nat) (k : Nat) :
    orderBytes os k = os.count k * 2 ^ k + orderBytes os (k + 1) := by
  unfold orderBytes
  induction os with
  | nil => simp
  | cons a rest ih =>
    rw [List.filter_cons, List.filter_cons, List.count_cons]
    rcases Nat.lt_trichotomy a k with h | rfl | h
    · simp [show ¬ k ≤ a by omega, show ¬ k + 1 ≤ a by omega, show ¬ a = k by omega, ih]
    · simp [show ¬ a + 1 ≤ a by omega, ih, Nat.add_mul]; omega
    · simp [show k ≤ a by omega, show k + 1 ≤ a by omega, show ¬ a = k by omega, ih]; omega

theorem orderBytes_dvd (os : List Nat) (k : Nat) : 2 ^ k ∣ orderBytes os k := by
  unfold orderBytes
  induction os with
  | nil => simp
  | cons a rest ih =>
    rw [List.filter_cons]
    split
    · rename_i h
      rw [List.map_cons, List.sum_cons]
      exact Nat.dvd_add (Nat.pow_dvd_pow 2 (by simpa using h)) ih
    · exact ih

theorem orderBytes_zero {os : List Nat} {k : Nat} (h : ∀ o ∈ os, o < k) : orderBytes os k = 0 := by
  unfold orderBytes
  rw [List.filter_eq_nil_iff.mpr fun o ho => by have := h o ho; simp; omega]; rfl

theorem demandBytes_eq (ds : List Demand) (k : Nat) :
    demandBytes k ds = orderBytes (ds.map (·.order)) k := by
  simp [demandBytes, orderBytes, List.filter_map, Function.comp_def]

theorem freeBytes_eq (s : State) (k : Nat) :
    s.freeBytes k = orderBytes (s.free.map (·.order)) k := by
  simp [State.freeBytes, orderBytes, bytes, List.filter_map, Function.comp_def,
    show Block.size = fun b => 2 ^ b.order from rfl]

/-- Splits alone are enough exactly when, for each order, the free blocks at least that
large hold as many bytes as the demands at least that large ask for. -/
theorem splits_isOk {s : State} (hs : s.Invariant) (ds : List Demand) :
    (∃ n, splits s ds = .ok n) ↔
      ∀ d ∈ ds, s.minOrder ≤ d.order ∧ demandBytes d.order ds ≤ s.freeBytes d.order := by
  obtain ⟨t1, t2⟩ := le_topOrder s ds
  have hW : ∀ k, topOrder s ds < k → demandBytes k ds = 0 := fun k hk => by
    rw [demandBytes_eq]
    refine orderBytes_zero fun o ho => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ho
    have := t2 d hd; omega
  have key : ∀ i k, k + i = topOrder s ds + 1 →
      (splitsAt s ds (topOrder s ds + 1) = 0 ↔
        splitsAt s ds k * 2 ^ k + demandBytes k ds ≤ s.freeBytes k ∧
          ∀ j, k < j → demandBytes j ds ≤ s.freeBytes j) := by
    intro i
    induction i with
    | zero =>
      intro k hk
      have hk : k = topOrder s ds + 1 := by omega
      subst hk
      have hF : s.freeBytes (topOrder s ds + 1) = 0 := by
        rw [freeBytes_eq]
        refine orderBytes_zero fun o ho => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ho
        have := free_order_le hs hb; omega
      rw [hW _ (Nat.lt_succ_self _), hF]
      have hp := Nat.two_pow_pos (topOrder s ds + 1)
      constructor
      · intro h; rw [h]
        exact ⟨by omega, fun j hj => by rw [hW j (by omega)]; exact Nat.zero_le _⟩
      · rintro ⟨h, -⟩
        rcases Nat.eq_zero_or_pos (splitsAt s ds (topOrder s ds + 1)) with h0 | h0
        · exact h0
        · have := Nat.mul_le_mul h0 hp; omega
    | succ i ih =>
      intro k hk
      rw [ih (k + 1) (by omega)]
      have e1 : demandBytes k ds = demandsOf ds k * 2 ^ k + demandBytes (k + 1) ds := by
        rw [demandBytes_eq, demandBytes_eq, orderBytes_step]; rfl
      have e2 : s.freeBytes k = s.freeAt k * 2 ^ k + s.freeBytes (k + 1) := by
        rw [freeBytes_eq, freeBytes_eq, orderBytes_step]; rfl
      obtain ⟨w, hw⟩ : 2 ^ (k + 1) ∣ demandBytes (k + 1) ds := by
        rw [demandBytes_eq]; exact orderBytes_dvd ..
      obtain ⟨u, hu⟩ : 2 ^ (k + 1) ∣ s.freeBytes (k + 1) := by
        rw [freeBytes_eq]; exact orderBytes_dvd ..
      have hp := Nat.two_pow_pos k
      have cancel : ∀ a b : Nat, a * 2 ^ k ≤ b * 2 ^ k ↔ a ≤ b := fun a b =>
        Nat.mul_le_mul_right_iff hp
      have p2 : ∀ a, a * 2 ^ (k + 1) = 2 * a * 2 ^ k := fun a => by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc, Nat.mul_comm a]
      rw [Nat.mul_comm, p2] at hw hu
      have a1 : splitsAt s ds (k + 1) * 2 ^ (k + 1) + demandBytes (k + 1) ds ≤
          s.freeBytes (k + 1) ↔ 2 * splitsAt s ds (k + 1) + 2 * w ≤ 2 * u := by
        rw [p2, hw, hu, ← Nat.add_mul, cancel]
      have a2 : splitsAt s ds k * 2 ^ k + demandBytes k ds ≤ s.freeBytes k ↔
          splitsAt s ds k + (demandsOf ds k + 2 * w) ≤ s.freeAt k + 2 * u := by
        rw [e1, e2, hw, hu, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, cancel]
      have a3 : demandBytes (k + 1) ds ≤ s.freeBytes (k + 1) ↔ 2 * w ≤ 2 * u := by
        rw [hw, hu, cancel]
      rw [a1, a2]
      have e3 : splitsAt s ds (k + 1) =
        (demandsOf ds k + splitsAt s ds k - s.freeAt k + 1) / 2 := rfl
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, fun j hj => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hj
        · exact a3.mpr (by omega)
        · exact h2 j hj
      · rintro ⟨h1, h2⟩
        have := a3.mp (h2 (k + 1) (by omega))
        exact ⟨by omega, fun j hj => h2 j (by omega)⟩
  have all : splitsAt s ds (topOrder s ds + 1) = 0 ↔ ∀ j, demandBytes j ds ≤ s.freeBytes j := by
    rw [key _ 0 (Nat.zero_add _)]
    simp only [splitsAt, Nat.zero_mul, Nat.zero_add]
    constructor
    · rintro ⟨h1, h2⟩ j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact h1
      · exact h2 j hj
    · exact fun h => ⟨h 0, fun j _ => h j⟩
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨h1, h2, -⟩ := (splits_ok hs (Nat.le_refl _) n).mp h
    exact fun d hd => ⟨h1 d hd, all.mp h2 _⟩
  · intro h
    refine ⟨_, (splits_ok hs (Nat.le_refl _) _).mpr ⟨fun d hd => (h d hd).1, all.mpr ?_, rfl⟩⟩
    -- between two orders that are asked for, the demand stays and the free bytes only fall
    have down : ∀ i j, j + i = topOrder s ds + 1 → demandBytes j ds ≤ s.freeBytes j := by
      intro i
      induction i with
      | zero => intro j hj; rw [hW j (by omega)]; exact Nat.zero_le _
      | succ i ih =>
        intro j hj
        by_cases hd : ∃ d ∈ ds, d.order = j
        · obtain ⟨d, hd, rfl⟩ := hd; exact (h d hd).2
        · have h0 : (ds.map (·.order)).count j = 0 := List.count_eq_zero.mpr fun hk => by
            obtain ⟨d, h1, h2⟩ := List.mem_map.mp hk; exact hd ⟨d, h1, h2⟩
          have := ih (j + 1) (by omega)
          rw [demandBytes_eq, orderBytes_step, h0, ← demandBytes_eq, freeBytes_eq,
            orderBytes_step, ← freeBytes_eq]
          omega
    intro j
    rcases Nat.lt_or_ge (topOrder s ds) j with hj | hj
    · rw [hW j hj]; exact Nat.zero_le _
    · exact down (topOrder s ds + 1 - j) j (by omega)

/-- With no merge left to make, the wholly free regions are the free blocks. -/
theorem Tree.regions_merged {k : Nat} (t : Tree) : ∀ {base o : Nat},
    t.firstMerge base o = none →
      t.regions k base o = (t.freeBlocks base o).filter (k ≤ ·.order) := by
  induction t with
  | free => intro base o _; simp [regions, isFree, freeBlocks, List.filter_cons]
  | live => intro base o _; simp [regions, isFree, freeBlocks]
  | node l u ihl ihu =>
    intro base o h
    have hf : ¬ (node l u).isFree = true := fun hf => by have := firstMerge_none hf h; cases this
    have hb : ¬ (l = .free ∧ u = .free) := by rintro ⟨rfl, rfl⟩; exact hf rfl
    rw [show (node l u).firstMerge base o = (l.firstMerge base (o - 1)).or
      (u.firstMerge (base + 2 ^ (o - 1)) (o - 1)) by
        cases l <;> cases u <;> simp_all [firstMerge], Option.or_eq_none_iff] at h
    unfold regions
    rw [ite_eq_right hf, freeBlocks, List.filter_append, ← ihl h.1, ← ihu h.2]

/-- Once `nextMerge` finds nothing, `splits` says yes whenever `fits` does. -/
theorem splits_of_merged {s : State} (hs : s.Invariant) (hm : nextMerge s = none)
    {ds : List Demand} (h : fits s ds = .ok ()) : ∃ n, splits s ds = .ok n := by
  refine (splits_isOk hs ds).mpr fun d hd => ?_
  have : s.regions d.order = s.free.filter (d.order ≤ ·.order) := by
    have key : ∀ rs : List (Block × Tree),
        rs.findSome? (fun (r, t) => t.firstMerge r.offset r.order) = none →
        (rs.flatMap fun (r, t) => t.regions d.order r.offset r.order) =
          (rs.flatMap fun (r, t) => t.freeBlocks r.offset r.order).filter
            (d.order ≤ ·.order) := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons q rest ih =>
        intro h
        rw [List.findSome?_eq_none_iff] at h
        rw [List.flatMap_cons, List.flatMap_cons, List.filter_append,
          ih (List.findSome?_eq_none_iff.mpr fun x hx => h x (List.mem_cons_of_mem _ hx)),
          ← Tree.regions_merged q.2 (h q (List.mem_cons_self ..))]
    exact key s.roots hm
  have h' := fits_ok.mp h d hd
  rw [State.roomBytes, this] at h'
  exact h'

end Cada.BlockTree
