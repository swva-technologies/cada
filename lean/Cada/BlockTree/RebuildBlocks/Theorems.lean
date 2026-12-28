-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Rebuild.Theorems
import Cada.BlockTree.RebuildBlocks.Refinement
import Cada.BlockTree.Theorems.Division

/-!
# A tree from all its blocks: theorems

* `fromAllBlocks_accepts_iff`: a list is accepted exactly when some tree over the roots has
  these blocks, each of them once.
* `fromAllBlocks_spec`: that is the tree it makes. Its live blocks are the leaves that are
  marked held, and its free blocks the other leaves.
* `fromAllBlocks_blocks`: the blocks of any tree that can be reached give that tree back, in
  whatever order they are listed.
* `rebuildBlocks_restores`: so does the running core.
-/

namespace Cada.BlockTree

/-! ## The blocks of a tree -/

/-- A divided block has both halves and is larger than the smallest block. -/
theorem Tree.divided {m : Nat} (t : Tree) : ∀ {base o : Nat} {b : Block}, t.WellFormed m o →
    b ∈ t.blocks base o → b ∈ t.liveBlocks base o ∨ b ∈ t.freeBlocks base o ∨
      (b.lower ∈ t.blocks base o ∧ b.upper ∈ t.blocks base o ∧ m < b.order) := by
  have top : ∀ (t : Tree) (x y : Nat), (⟨x, y⟩ : Block) ∈ t.blocks x y := by
    intro t x y; cases t <;> simp [blocks]
  induction t with
  | free => intro base o b _ h; exact .inr (.inl (by simpa [blocks, freeBlocks] using h))
  | live => intro base o b _ h; exact .inl (by simpa [blocks, liveBlocks] using h)
  | node l u ihl ihu =>
    intro base o b ⟨ho, hl, hu⟩ h
    simp only [blocks, List.mem_cons, List.mem_append, liveBlocks, freeBlocks] at h ⊢
    rcases h with rfl | h | h
    · exact .inr (.inr ⟨.inr (.inl (top ..)), .inr (.inr (top ..)), ho⟩)
    · rcases ihl hl h with h | h | h
      · exact .inl (.inl h)
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr ⟨.inr (.inl h.1), .inr (.inl h.2.1), h.2.2⟩)
    · rcases ihu hu h with h | h | h
      · exact .inl (.inr h)
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr ⟨.inr (.inr h.1), .inr (.inr h.2.1), h.2.2⟩)

/-- A block that is neither live nor free has both halves and is larger than the smallest. -/
theorem divided {s : State} (hs : s.Invariant) {b : Block} (h : b ∈ s.blocks) :
    b ∈ s.live ∨ b ∈ s.free ∨
      (b.lower ∈ s.blocks ∧ b.upper ∈ s.blocks ∧ s.minOrder < b.order) := by
  obtain ⟨p, hp, h⟩ := mem_blocks.mp h
  rcases Tree.divided _ (hs.root hp).1 h with h | h | h
  · exact .inl (mem_live.mpr ⟨p, hp, h⟩)
  · exact .inr (.inl (mem_free.mpr ⟨p, hp, h⟩))
  · exact .inr (.inr ⟨mem_blocks.mpr ⟨p, hp, h.1⟩, mem_blocks.mpr ⟨p, hp, h.2.1⟩, h.2.2⟩)

/-- A block of a tree is the whole of it, or half of another one. -/
theorem Tree.parent {m : Nat} (t : Tree) : ∀ {base o : Nat} {b : Block}, t.WellFormed m o →
    b ∈ t.blocks base o → b = ⟨base, o⟩ ∨ ∃ a ∈ t.blocks base o, a.lower ∈ t.blocks base o ∧
      a.upper ∈ t.blocks base o ∧ m < a.order ∧ (b = a.lower ∨ b = a.upper) := by
  have top : ∀ (t : Tree) (x y : Nat), (⟨x, y⟩ : Block) ∈ t.blocks x y := by
    intro t x y; cases t <;> simp [blocks]
  induction t with
  | free | live => intro base o b _ h; exact .inl (by simpa [blocks] using h)
  | node l u ihl ihu =>
    intro base o b ⟨ho, hl, hu⟩ h
    simp only [blocks, List.mem_cons, List.mem_append] at h ⊢
    have here : ∀ c : Block, c = ⟨base, o - 1⟩ ∨ c = ⟨base + 2 ^ (o - 1), o - 1⟩ →
        ∃ a : Block, (a = ⟨base, o⟩ ∨ a ∈ l.blocks base (o - 1) ∨
          a ∈ u.blocks (base + 2 ^ (o - 1)) (o - 1)) ∧
        (a.lower = ⟨base, o⟩ ∨ a.lower ∈ l.blocks base (o - 1) ∨
          a.lower ∈ u.blocks (base + 2 ^ (o - 1)) (o - 1)) ∧
        (a.upper = ⟨base, o⟩ ∨ a.upper ∈ l.blocks base (o - 1) ∨
          a.upper ∈ u.blocks (base + 2 ^ (o - 1)) (o - 1)) ∧ m < a.order ∧
        (c = a.lower ∨ c = a.upper) :=
      fun c hc => ⟨⟨base, o⟩, .inl rfl, .inr (.inl (top ..)), .inr (.inr (top ..)), ho, hc⟩
    rcases h with h | h | h
    · exact .inl h
    · rcases ihl hl h with rfl | ⟨a, h1, h2, h3, h4⟩
      · exact .inr (here _ (.inl rfl))
      · exact .inr ⟨a, .inr (.inl h1), .inr (.inl h2), .inr (.inl h3), h4⟩
    · rcases ihu hu h with rfl | ⟨a, h1, h2, h3, h4⟩
      · exact .inr (here _ (.inr rfl))
      · exact .inr ⟨a, .inr (.inr h1), .inr (.inr h2), .inr (.inr h3), h4⟩

/-- A block is a root, or half of another block. -/
theorem parent {s : State} (hs : s.Invariant) {b : Block} (h : b ∈ s.blocks) :
    b ∈ s.config.roots ∨ ∃ a ∈ s.blocks, a.lower ∈ s.blocks ∧ a.upper ∈ s.blocks ∧
      s.minOrder < a.order ∧ (b = a.lower ∨ b = a.upper) := by
  obtain ⟨p, hp, h⟩ := mem_blocks.mp h
  rcases Tree.parent _ (hs.root hp).1 h with h | ⟨a, h1, h2, h3, h4⟩
  · exact .inl (List.mem_map.mpr ⟨p, hp, h.symm⟩)
  · exact .inr ⟨a, mem_blocks.mpr ⟨p, hp, h1⟩, mem_blocks.mpr ⟨p, hp, h2⟩,
      mem_blocks.mpr ⟨p, hp, h3⟩, h4⟩

/-- No block is there twice. -/
theorem blocks_nodup {s : State} (hs : s.Invariant) : s.blocks.Nodup := by
  refine (blocks_nested hs).imp fun {a b} h e => ?_
  subst e
  have := a.size_pos
  rcases h with h | h
  · omega
  · unfold Block.Disjoint Block.stop at h; omega

/-- A divided block is no leaf. -/
theorem divided_not_leaf {s : State} (hs : s.Invariant) {b : Block}
    (hl : b ∈ s.live ∨ b ∈ s.free) {c : Block} (hc : c ∈ s.blocks) (hi : c.Inside b) : c = b := by
  have key : ∀ (t : Tree) {m base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base →
      (b ∈ t.liveBlocks base o ∨ b ∈ t.freeBlocks base o) → c ∈ t.blocks base o → c = b := by
    intro t
    induction t with
    | free => intro m base o _ _ h1 h2; simp_all [Tree.liveBlocks, Tree.freeBlocks, Tree.blocks]
    | live => intro m base o _ _ h1 h2; simp_all [Tree.liveBlocks, Tree.freeBlocks, Tree.blocks]
    | node l u ihl ihu =>
      intro m base o ⟨ho, hl, hu⟩ hd h1 h2
      have dl := two_pow_dvd_pred hd
      have du := Tree.dvd_upper hd
      have hle := Block.Inside.order_le hi
      have hz := c.size_pos
      simp only [Tree.liveBlocks, Tree.freeBlocks, Tree.blocks, List.mem_append, List.mem_cons]
        at h1 h2
      have h1 : (b ∈ l.liveBlocks base (o - 1) ∨ b ∈ l.freeBlocks base (o - 1)) ∨
          (b ∈ u.liveBlocks (base + 2 ^ (o - 1)) (o - 1) ∨
            b ∈ u.freeBlocks (base + 2 ^ (o - 1)) (o - 1)) := by
        rcases h1 with (h | h) | (h | h) <;> simp [h]
      have wl : b ∈ l.liveBlocks base (o - 1) ∨ b ∈ l.freeBlocks base (o - 1) →
          Tree.Within m base (o - 1) b := fun h =>
        h.elim (Tree.live_within _ hl dl b) (Tree.free_within _ hl dl b)
      have wu : b ∈ u.liveBlocks (base + 2 ^ (o - 1)) (o - 1) ∨
          b ∈ u.freeBlocks (base + 2 ^ (o - 1)) (o - 1) →
          Tree.Within m (base + 2 ^ (o - 1)) (o - 1) b := fun h =>
        h.elim (Tree.live_within _ hu du b) (Tree.free_within _ hu du b)
      rcases h2 with rfl | h2 | h2
      · exfalso
        rcases h1 with h1 | h1
        · have := (wl h1).2.2.2.2; simp only at hle; omega
        · have := (wu h1).2.2.2.2; simp only at hle; omega
      · have w := Tree.blocks_within _ hl dl c h2
        rcases h1 with h1 | h1
        · exact ihl hl dl h1 h2
        · exfalso
          have := (wu h1).1
          unfold Tree.Within at w
          simp only [Block.Inside, Block.stop, Block.size] at hi hz; omega
      · have w := Tree.blocks_within _ hu du c h2
        rcases h1 with h1 | h1
        · exfalso
          have := (wl h1).2.1
          unfold Tree.Within at w
          simp only [Block.Inside, Block.stop, Block.size] at hi hz; omega
        · exact ihu hu du h1 h2
  have hroot : ∃ p ∈ s.roots, b ∈ p.2.liveBlocks p.1.offset p.1.order ∨
      b ∈ p.2.freeBlocks p.1.offset p.1.order := by
    rcases hl with h | h
    · obtain ⟨p, hp, h⟩ := mem_live.mp h; exact ⟨p, hp, .inl h⟩
    · obtain ⟨p, hp, h⟩ := mem_free.mp h; exact ⟨p, hp, .inr h⟩
  obtain ⟨p, hp, hb⟩ := hroot
  obtain ⟨q, hq, hc⟩ := mem_blocks.mp hc
  obtain ⟨hw, hd⟩ := hs.root hp
  obtain ⟨hw', hd'⟩ := hs.root hq
  have wb : Tree.Within s.minOrder p.1.offset p.1.order b :=
    hb.elim (Tree.live_within _ hw hd b) (Tree.free_within _ hw hd b)
  have wc := Tree.blocks_within _ hw' hd' c hc
  have hz := c.size_pos
  have e : p = q := Classical.byContradiction fun hne => by
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hq
    have hpw := List.pairwise_iff_getElem.mp (roots_pairwise hs)
    unfold Tree.Within at wb wc
    rcases Nat.lt_trichotomy i j with h | h | h
    · have := hpw i j hi' hj' h
      simp only [Block.Disjoint, Block.Inside, Block.stop, Block.size] at *; omega
    · subst h; exact hne rfl
    · have := hpw j i hj' hi' h
      simp only [Block.Disjoint, Block.Inside, Block.stop, Block.size] at *; omega
  subst e
  exact key p.2 hw hd hb hc

/-- A block of a tree is a leaf exactly when no other block is inside it. -/
theorem leaf_iff {s : State} (hs : s.Invariant) {b : Block} (hb : b ∈ s.blocks) :
    (b ∈ s.live ∨ b ∈ s.free) ↔ ∀ c ∈ s.blocks, c.Inside b → c = b := by
  refine ⟨fun h c hc hi => divided_not_leaf hs h hc hi, fun h => ?_⟩
  rcases divided hs hb with h' | h' | ⟨h1, -, h3⟩
  · exact .inl h'
  · exact .inr h'
  · exfalso
    have hp := two_pow_pred (o := b.order) (by omega)
    have := Nat.two_pow_pos (b.order - 1)
    have := congrArg Block.order (h _ h1
      ⟨Nat.le_refl _, by simp only [Block.stop, Block.size, Block.lower]; omega⟩)
    simp only [Block.lower] at this; omega

/-! ## One block -/

/-- The blocks of the list that are done, `done`, and the free ones, are all there are. -/
structure Mid (c : Config) (s : State) (done : List Block) : Prop where
  /-- It is a tree. -/
  inv : s.Invariant
  /-- Over the same roots. -/
  config : s.config = c
  /-- Every block is done or free. -/
  blocks : s.blocks.Perm (done ++ s.free)

/-- After a block is taken, it is among those that are done. -/
theorem takeBlock_mid {c : Config} {s s' : State} {done : List Block} (hm : Mid c s done)
    {b : Block} (h : takeBlock s b = .ok s') : Mid c s' (b :: done) := by
  obtain ⟨hs, hcfg, hb⟩ := hm
  unfold takeBlock at h
  split at h
  next s1 h1 =>
    cases h
    obtain ⟨g1, g2, -, g4⟩ := commit_spec hs h1
    refine ⟨g1, g2.trans hcfg, ?_⟩
    rw [show s'.blocks = s.blocks from commit_blocks h1]
    exact hb.trans ((g4.append_left done).trans List.perm_middle)
  next r h1 =>
    split at h
    case isFalse => cases h
    simp only [List.foldlM_cons, List.foldlM_nil] at h
    cases e1 : commit s (.release (b.above (b.order + 1))) with
    | error r => rw [e1] at h; cases h
    | ok s1 =>
      rw [e1] at h
      obtain ⟨g1, g2, -, g4⟩ := commit_spec hs e1
      have b1 : s1.blocks = s.blocks := commit_blocks e1
      cases e2 : commit s1 (.split (b.above (b.order + 1))) with
      | error r => simp only [bind, Except.bind, e2] at h; cases h
      | ok s2 =>
        obtain ⟨i1, i2, -, -, rest, i4, i5⟩ := commit_spec g1 e2
        have b2 := commit_blocks e2
        simp only at b2
        cases e3 : commit s2 (.take b) with
        | error r => simp only [bind, Except.bind, e2, e3] at h; cases h
        | ok s3 =>
          have : s3 = s' := by simpa [bind, Except.bind, e2, e3, pure, Except.pure] using h
          subst this
          obtain ⟨j1, j2, -, j4⟩ := commit_spec i1 e3
          refine ⟨j1, j2.trans (i2.trans (g2.trans hcfg)), ?_⟩
          rw [show s3.blocks = s2.blocks from commit_blocks e3]
          have hrest : rest.Perm s.free := (i4.symm.trans g4).cons_inv
          rw [b1] at b2
          refine b2.trans ?_
          refine (((hb.trans (hrest.symm.append_left done)).cons _).cons _).trans ?_
          refine .trans ?_ ((j4.append_left done).trans List.perm_middle)
          refine .trans ?_ (i5.symm.append_left done)
          exact ((List.perm_middle.trans (List.perm_middle.cons _)).symm)

/-- In a tree that is on its way to `t`, the next block of `t` can be taken. -/
theorem takeBlock_ok {s t : State} {done : List Block} (hm : Mid t.config s done)
    (ht : t.Invariant) (hsub : ∀ x ∈ s.blocks, x ∈ t.blocks) {b : Block} (hb : b ∈ t.blocks)
    (hnew : b ∉ done) (hup : ∀ a ∈ t.blocks, a.order = b.order + 1 → a ∈ done) :
    ∃ s', takeBlock s b = .ok s' ∧ ∀ x ∈ s'.blocks, x ∈ t.blocks := by
  obtain ⟨hs, hcfg, hbl⟩ := hm
  unfold takeBlock
  by_cases hf : b ∈ s.free
  · obtain ⟨s', h⟩ := (take_step_accepts_iff hs b).mpr hf
    refine ⟨s', by rw [h], ?_⟩
    rw [show s'.blocks = s.blocks from commit_blocks h]; exact hsub
  · have hno : b ∉ s.blocks := fun h => (List.mem_append.mp (hbl.subset h)).elim hnew hf
    cases h0 : commit s (.take b) with
    | ok s' => exact absurd ((take_step_accepts_iff hs b).mp ⟨s', h0⟩) hf
    | error r =>
      dsimp only
      rcases parent ht hb with hr | ⟨a, ha, hlo, hhi, hdiv, hba⟩
      · exact absurd (root_mem_blocks (hcfg ▸ hr)) hno
      -- the block that `b` is a half of
      obtain ⟨hal, ⟨r', hr', hir⟩, hmin⟩ := blocks_geometry ht ha
      have ho : a.order = b.order + 1 := by
        rcases hba with rfl | rfl <;> simp only [Block.lower, Block.upper] <;> omega
      have hp := two_pow_pred (o := a.order) (by omega)
      have := Nat.two_pow_pos (a.order - 1)
      have hin : b.Inside a := by
        rcases hba with rfl | rfl <;> refine ⟨?_, ?_⟩ <;>
          simp only [Block.stop, Block.size, Block.lower, Block.upper] <;> omega
      have eab : b.above (b.order + 1) = a := by rw [← ho]; exact above_eq hal hin
      have hlt : b.order < s.config.maxOrder := by
        have h1 := Config.le_maxOrder (hcfg ▸ hr' : r' ∈ s.config.roots)
        have h2 := Block.Inside.order_le hir
        omega
      have hdone := hup a ha ho
      have has : a ∈ s.blocks := hbl.symm.subset (List.mem_append_left _ hdone)
      have hnd := (hbl.nodup_iff).mp (blocks_nodup hs)
      have hnf : a ∉ s.free := fun h => (List.nodup_append.mp hnd).2.2 a hdone a h rfl
      have hlive : a ∈ s.live := by
        rcases block_cases has with h | h | h
        · exact h
        · exact absurd h hnf
        · exact absurd (hba.elim (fun e => e ▸ h.1) (fun e => e ▸ h.2)) hno
      rw [ite_eq_left hlt, eab]
      obtain ⟨s1, h1⟩ := (release_accepts_iff hs a).mpr hlive
      have h1 : commit s (.release a) = .ok s1 := h1
      obtain ⟨g1, g2, -, g4⟩ := commit_spec hs h1
      have hm1 : s1.minOrder < a.order := by
        have e1 : s1.minOrder = s.minOrder := congrArg Config.minOrder g2
        have e2 : s.minOrder = t.minOrder := congrArg Config.minOrder hcfg
        omega
      obtain ⟨s2, h2⟩ := (split_accepts_iff g1 a).mpr ⟨g4.symm.subset (List.mem_cons_self ..), hm1⟩
      obtain ⟨i1, i2, -, -, rest, -, i5⟩ := commit_spec g1 h2
      have hbf : b ∈ s2.free := i5.symm.subset (by rcases hba with e | e <;> simp [e])
      obtain ⟨s3, h3⟩ := (take_step_accepts_iff i1 b).mpr hbf
      refine ⟨s3, by simp [List.foldlM_cons, bind, Except.bind, h1, h2, h3, pure, Except.pure], ?_⟩
      intro x hx
      rw [show s3.blocks = s2.blocks from commit_blocks h3] at hx
      have hx := (commit_blocks h2).subset hx
      rw [show s1.blocks = s.blocks from commit_blocks h1] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hlo
      · exact hhi
      · exact hsub x hx

/-! ## One order -/

/-- The blocks of the list that `p` accepts. -/
noncomputable def blocksWhere (p : Nat → Bool) (list : List Leaf) : List Block :=
  (list.map (·.block)).filter fun b => p b.order

/-- Two parts of the list that share no order make up a third. -/
theorem blocksWhere_split {p q r : Nat → Bool} {list : List Leaf}
    (h : ∀ l ∈ list, r l.block.order = (p l.block.order || q l.block.order) ∧
      ¬ (p l.block.order ∧ q l.block.order)) :
    (blocksWhere q list ++ blocksWhere p list).Perm (blocksWhere r list) := by
  induction list with
  | nil => exact .refl _
  | cons l rest ih =>
    have hl := h l (List.mem_cons_self ..)
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold blocksWhere at ih ⊢
    simp only [List.map_cons, List.filter_cons, hl.1]
    cases hp : p l.block.order <;> cases hq : q l.block.order
    · simpa using ih
    · simpa using ih
    · simpa using List.perm_middle.trans (ih.cons _)
    · exact absurd ⟨hp, hq⟩ hl.2

/-- The order of the blocks that are done does not matter. -/
theorem Mid.perm {c : Config} {s : State} {done done' : List Block} (h : Mid c s done)
    (hp : done.Perm done') : Mid c s done' :=
  ⟨h.inv, h.config, h.blocks.trans (hp.append_right _)⟩

/-- After the blocks of one order are taken, they are among those that are done. -/
theorem takeOrder_mid {c : Config} (k : Nat) : ∀ {list : List Leaf} {s s' : State}
    {done : List Block}, Mid c s done → takeOrder s k list = .ok s' →
      Mid c s' (blocksWhere (· == k) list ++ done) := by
  intro list
  induction list with
  | nil => intro s s' done hm h; cases h; exact hm
  | cons l rest ih =>
    intro s s' done hm h
    unfold takeOrder at h
    split at h
    next hk =>
      split at h
      next s1 h1 =>
        refine (ih (takeBlock_mid hm h1) h).perm ?_
        simp [blocksWhere, hk]
      next => cases h
    next hk => simpa [blocksWhere, hk] using ih hm h

/-- In a tree on its way to `t`, the blocks of `t` of the next order can all be taken. -/
theorem takeOrder_ok {t : State} (ht : t.Invariant) (k : Nat) : ∀ {list : List Leaf} {s : State}
    {done : List Block}, Mid t.config s done → (∀ x ∈ s.blocks, x ∈ t.blocks) →
      (∀ l ∈ list, l.block ∈ t.blocks) → (blocksWhere (· == k) list ++ done).Nodup →
      (∀ a ∈ t.blocks, a.order = k + 1 → a ∈ done) →
      ∃ s', takeOrder s k list = .ok s' ∧ ∀ x ∈ s'.blocks, x ∈ t.blocks := by
  intro list
  induction list with
  | nil => intro s done _ hsub _ _ _; exact ⟨s, rfl, hsub⟩
  | cons l rest ih =>
    intro s done hm hsub hl hn hup
    have hl' : ∀ x ∈ rest, x.block ∈ t.blocks := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    unfold takeOrder
    by_cases hk : l.block.order = k
    · have hn' : (l.block :: (blocksWhere (· == k) rest ++ done)).Nodup := by
        simpa [blocksWhere, hk] using hn
      obtain ⟨s1, h1, h2⟩ := takeBlock_ok hm ht hsub (hl l (List.mem_cons_self ..))
        (fun h => (List.nodup_cons.mp hn').1 (List.mem_append_right _ h)) (hk ▸ hup)
      rw [ite_eq_left hk, h1]
      exact ih (takeBlock_mid hm h1) h2 hl' ((List.perm_middle.nodup_iff).mpr hn')
        fun a ha ho => List.mem_cons_of_mem _ (hup a ha ho)
    · rw [ite_eq_right hk]
      exact ih hm hsub hl' (by simpa [blocksWhere, hk] using hn) hup

/-! ## All orders -/

/-- After every order, all blocks of the list are done. -/
theorem takeOrders_mid {c : Config} {list : List Leaf}
    (hmin : ∀ l ∈ list, c.minOrder ≤ l.block.order) (k : Nat) : ∀ {s s' : State},
      Mid c s (blocksWhere (decide <| k < ·) list) → takeOrders s list k = .ok s' →
      Mid c s' (list.map (·.block)) := by
  have whole : ∀ (p q : Nat → Bool), (∀ l ∈ list, (p l.block.order || q l.block.order) = true ∧
      ¬ (p l.block.order ∧ q l.block.order)) →
      (blocksWhere q list ++ blocksWhere p list).Perm (list.map (·.block)) := by
    intro p q h
    refine (blocksWhere_split (r := fun _ => true) fun l hl => ⟨(h l hl).1.symm, (h l hl).2⟩).trans
      (.of_eq ?_)
    simp [blocksWhere]
  induction k with
  | zero =>
    intro s s' hm h
    refine (takeOrder_mid 0 hm h).perm (whole _ _ fun l _ => ?_)
    simp; omega
  | succ k ih =>
    intro s s' hm h
    unfold takeOrders at h
    split at h
    next => cases h
    next s1 h1 =>
      have hm1 := takeOrder_mid (k + 1) hm h1
      split at h
      next =>
        refine ih (hm1.perm (blocksWhere_split fun l _ => ?_)) h
        exact ⟨by rw [Bool.eq_iff_iff]; simp; omega, by simp; omega⟩
      next hk =>
        cases h
        have em : s.minOrder = c.minOrder := congrArg Config.minOrder hm.config
        refine hm1.perm (whole _ _ fun l hl => ?_)
        have := hmin l hl
        simp only [beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true]
        omega

/-- If the list has the blocks of `t`, they can all be taken. -/
theorem takeOrders_ok {t : State} (ht : t.Invariant) {list : List Leaf}
    (hl : t.blocks.Perm (list.map (·.block))) (k : Nat) : ∀ {s : State},
      Mid t.config s (blocksWhere (decide <| k < ·) list) → (∀ x ∈ s.blocks, x ∈ t.blocks) →
      ∃ s', takeOrders s list k = .ok s' ∧ ∀ x ∈ s'.blocks, x ∈ t.blocks := by
  have hn : (list.map (·.block)).Nodup := hl.nodup_iff.mp (blocks_nodup ht)
  have hin : ∀ l ∈ list, l.block ∈ t.blocks := fun l h =>
    hl.symm.subset (List.mem_map.mpr ⟨l, h, rfl⟩)
  have one : ∀ (k : Nat) {s : State}, Mid t.config s (blocksWhere (decide <| k < ·) list) →
      (∀ x ∈ s.blocks, x ∈ t.blocks) →
      ∃ s', takeOrder s k list = .ok s' ∧ ∀ x ∈ s'.blocks, x ∈ t.blocks := by
    intro k s hm hsub
    refine takeOrder_ok ht k hm hsub hin ?_ fun a ha ho => ?_
    · refine ((blocksWhere_split (r := (decide <| k ≤ ·)) fun l _ => ?_).nodup_iff).mpr
        (hn.sublist List.filter_sublist)
      exact ⟨by rw [Bool.eq_iff_iff]; simp; omega, by simp; omega⟩
    · exact List.mem_filter.mpr ⟨hl.subset ha, by simp [ho]⟩
  induction k with
  | zero => intro s hm hsub; exact one 0 hm hsub
  | succ k ih =>
    intro s hm hsub
    obtain ⟨s1, h1, h2⟩ := one (k + 1) hm hsub
    unfold takeOrders
    rw [h1]
    simp only
    split
    · refine ih ((takeOrder_mid (k + 1) hm h1).perm (blocksWhere_split fun l _ => ?_)) h2
      exact ⟨by rw [Bool.eq_iff_iff]; simp; omega, by simp; omega⟩
    · exact ⟨s1, rfl, h2⟩

/-! ## Giving back what nobody holds -/

/-- A refused release changes nothing, and any other frees one block. -/
theorem freeLeaves_all : ∀ {list : List Leaf} {s : State}, s.Invariant →
    (list.map (·.block)).Nodup →
    let s' := freeLeaves s list
    s'.Invariant ∧ s'.config = s.config ∧ s'.blocks = s.blocks ∧
      (∀ b, b ∈ s'.live ↔ b ∈ s.live ∧ ⟨b, false⟩ ∉ list) ∧
      (∀ b, b ∈ s'.free ↔ b ∈ s.free ∨ b ∈ s.live ∧ ⟨b, false⟩ ∈ list) := by
  intro list
  induction list with
  | nil => intro s hs _; exact ⟨hs, rfl, rfl, by simp [freeLeaves], by simp [freeLeaves]⟩
  | cons l rest ih =>
    intro s hs hn
    obtain ⟨b, held⟩ := l
    have hr : b ∉ rest.map (·.block) ∧ (rest.map (·.block)).Nodup :=
      List.nodup_cons.mp (by simpa using hn)
    unfold freeLeaves
    cases held with
    | true => simpa using ih hs hr.2
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rcases attempt_cases s (.release b) with h | ⟨⟨r, h⟩, e⟩
      · obtain ⟨h1, h2, h3, h4⟩ := commit_spec hs h
        have hb : (s.attempt (.release b)).blocks = s.blocks := commit_blocks h
        obtain ⟨i1, i2, i3, i4, i5⟩ := ih h1 hr.2
        have hnd : (b :: (s.attempt (.release b)).live).Nodup :=
          h3.nodup_iff.mp ((live_pairwise hs).imp fun {x y} h e => by
            subst e; have := x.size_pos; unfold Block.Disjoint Block.stop at h; omega)
        have hx : ∀ x, x ∈ s.live ↔ x = b ∨ x ∈ (s.attempt (.release b)).live := fun x =>
          h3.mem_iff.trans List.mem_cons
        have hy : ∀ x, x ∈ (s.attempt (.release b)).free ↔ x = b ∨ x ∈ s.free := fun x =>
          h4.mem_iff.trans List.mem_cons
        have hnot := (List.nodup_cons.mp hnd).1
        refine ⟨i1, i2.trans h2, i3.trans hb, fun x => ?_, fun x => ?_⟩
        · rw [i4, hx, List.mem_cons]
          by_cases e : x = b
          · subst e; simp [hnot]
          · simp [e]
        · rw [i5, hx, hy, List.mem_cons]
          by_cases e : x = b
          · subst e; simp
          · simp [e]
      · obtain ⟨i1, i2, i3, i4, i5⟩ := ih hs hr.2
        have hnb : b ∉ s.live := fun hb => by
          obtain ⟨s', h'⟩ := (release_accepts_iff hs b).mpr hb
          have h' : commit s (.release b) = .ok s' := h'
          rw [h] at h'; cases h'
        rw [e]
        refine ⟨i1, i2, i3, fun x => ?_, fun x => ?_⟩
        · rw [i4, List.mem_cons]
          by_cases e : x = b
          · subst e; simp [hnb]
          · simp [e]
        · rw [i5, List.mem_cons]
          by_cases e : x = b
          · subst e; simp [hnb]
          · simp [e]

/-! ## The whole call -/

/-- When a tree starts, its blocks are the roots, and they are free. -/
theorem started_blocks_free {c : Config} {s : State} (h : start c = .ok s) :
    s.blocks = s.free ∧ ∀ x ∈ s.blocks, x ∈ c.roots := by
  obtain ⟨-, rfl⟩ := start_ok h
  have e : ∀ l : List Block, l.flatMap (fun r => [(⟨r.offset, r.order⟩ : Block)]) = l := by
    intro l; induction l <;> simp_all
  simp [State.blocks, State.free, Tree.blocks, Tree.freeBlocks, List.flatMap_map, e]

/-- What `fromAllBlocks` did, when it accepts: all blocks were taken, and then the leaves that
nobody holds were given back. -/
theorem fromAllBlocks_ok {c : Config} {list : List Leaf} {s : State}
    (h : fromAllBlocks c list = .ok s) :
    ∃ t : State, t.Invariant ∧ t.config = c ∧ t.blocks.Perm (list.map (·.block)) ∧ t.free = [] ∧
      s = freeLeaves t list := by
  unfold fromAllBlocks at h
  split at h
  next => cases h
  next s₀ e =>
    obtain ⟨hs, rfl, hl⟩ := start_spec e
    split at h
    next hall =>
      simp only [List.all_eq_true, decide_eq_true_eq] at hall
      split at h
      next => cases h
      next t ht =>
        split at h
        next hf =>
          cases h
          have h0 : Mid s₀.config s₀ (blocksWhere (decide <| s₀.config.maxOrder < ·) list) := by
            have : blocksWhere (decide <| s₀.config.maxOrder < ·) list = [] := by
              simp only [blocksWhere, List.filter_eq_nil_iff, List.mem_map, decide_eq_true_eq]
              rintro _ ⟨l, hl', rfl⟩
              exact Nat.not_lt.mpr (hall l hl').2
            rw [this]
            exact ⟨hs, rfl, .of_eq (started_blocks_free e).1⟩
          have hm := takeOrders_mid (fun l hl => (hall l hl).1) _ h0 ht
          exact ⟨t, hm.inv, hm.config, by simpa [hf] using hm.blocks, hf, rfl⟩
        next => cases h
    next => cases h

/-- **The tree that is made has the blocks of the list.** Its live blocks are the leaves that
the list says are held, and its free blocks the other leaves: those of its blocks that no other
block is inside of. What the list says of a divided block is ignored. -/
theorem fromAllBlocks_spec {c : Config} {list : List Leaf} {s : State}
    (h : fromAllBlocks c list = .ok s) :
    s.Invariant ∧ s.config = c ∧ s.blocks.Perm (list.map (·.block)) ∧
      (∀ b, b ∈ s.live ↔ ⟨b, true⟩ ∈ list ∧ ∀ l ∈ list, l.block.Inside b → l.block = b) ∧
      (∀ b, b ∈ s.free ↔ ⟨b, false⟩ ∈ list ∧ ∀ l ∈ list, l.block.Inside b → l.block = b) := by
  obtain ⟨t, ht, rfl, hb, hf, rfl⟩ := fromAllBlocks_ok h
  have hn := hb.nodup_iff.mp (blocks_nodup ht)
  obtain ⟨h1, h2, h3, h4, h5⟩ := freeLeaves_all ht hn
  have hleaf : ∀ b, b ∈ t.live ↔ (⟨b, true⟩ ∈ list ∨ ⟨b, false⟩ ∈ list) ∧
      ∀ l ∈ list, l.block.Inside b → l.block = b := by
    intro b
    have hin : b ∈ t.blocks ↔ (⟨b, true⟩ ∈ list ∨ ⟨b, false⟩ ∈ list) := by
      rw [hb.mem_iff, List.mem_map]
      constructor
      · rintro ⟨⟨b', held⟩, h, rfl⟩; cases held <;> simp [h]
      · rintro (h | h) <;> exact ⟨_, h, rfl⟩
    have hall : (∀ x ∈ t.blocks, x.Inside b → x = b) ↔
        ∀ l ∈ list, l.block.Inside b → l.block = b := by
      constructor
      · intro h l hl; exact h _ (hb.symm.subset (List.mem_map.mpr ⟨l, hl, rfl⟩))
      · intro h x hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (hb.subset hx); exact h l hl
    rw [← hin, ← hall]
    constructor
    · intro h
      have := leaf_mem_blocks (.inl h)
      exact ⟨this, (leaf_iff ht this).mp (.inl h)⟩
    · intro ⟨h, h'⟩
      exact ((leaf_iff ht h).mpr h').resolve_right (by simp [hf])
  have one : ∀ b, ⟨b, true⟩ ∈ list → ⟨b, false⟩ ∉ list := by
    intro b h1 h2
    have := List.pairwise_map.mp hn
    obtain ⟨i, hi, e1⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨j, hj, e2⟩ := List.mem_iff_getElem.mp h2
    have hp := List.pairwise_iff_getElem.mp this
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact hp i j hi hj h (by rw [e1, e2])
    · subst h; rw [e1] at e2; cases e2
    · exact hp j i hj hi h (by rw [e1, e2])
  refine ⟨h1, h2, .trans (.of_eq h3) hb, fun b => ?_, fun b => ?_⟩
  · rw [h4, hleaf]
    exact ⟨fun ⟨⟨h, h'⟩, h''⟩ => ⟨h.resolve_right h'', h'⟩,
      fun ⟨h, h'⟩ => ⟨⟨.inl h, h'⟩, one b h⟩⟩
  · rw [h5, hleaf, hf]
    exact ⟨fun h => (h.resolve_left (by simp)).elim fun h h' => ⟨h', h.2⟩,
      fun ⟨h, h'⟩ => .inr ⟨⟨.inr h, h'⟩, h⟩⟩

/-- **A list is accepted exactly when some tree over the roots has these blocks,** each of them
once. So a list that lacks a block is refused, a divided one included, and so is one with a
block twice or with a block of another tree. -/
theorem fromAllBlocks_accepts_iff (c : Config) (list : List Leaf) :
    (∃ s, fromAllBlocks c list = .ok s) ↔
      ∃ s : State, s.Invariant ∧ s.config = c ∧ s.blocks.Perm (list.map (·.block)) := by
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨h1, h2, h3, -⟩ := fromAllBlocks_spec h
    exact ⟨s, h1, h2, h3⟩
  · rintro ⟨t, ht, rfl, hb⟩
    obtain ⟨s₀, e⟩ := start_isOk ht.1
    obtain ⟨hs, hc, -⟩ := start_spec e
    have hin : ∀ l ∈ list, l.block ∈ t.blocks := fun l h =>
      hb.symm.subset (List.mem_map.mpr ⟨l, h, rfl⟩)
    have hall : ∀ l ∈ list, t.config.minOrder ≤ l.block.order ∧
        l.block.order ≤ t.config.maxOrder := by
      intro l hl
      obtain ⟨-, ⟨r, hr, hi⟩, h⟩ := blocks_geometry ht (hin l hl)
      exact ⟨h, Nat.le_trans (Block.Inside.order_le hi) (Config.le_maxOrder hr)⟩
    have h0 : blocksWhere (decide <| t.config.maxOrder < ·) list = [] := by
      simp only [blocksWhere, List.filter_eq_nil_iff, List.mem_map, decide_eq_true_eq]
      rintro _ ⟨l, hl', rfl⟩
      exact Nat.not_lt.mpr (hall l hl').2
    have hfree := started_blocks_free e
    have hm : Mid t.config s₀ (blocksWhere (decide <| t.config.maxOrder < ·) list) := by
      rw [h0]; exact ⟨hs, hc, .of_eq hfree.1⟩
    have hsub : ∀ x ∈ s₀.blocks, x ∈ t.blocks := fun x hx => root_mem_blocks (hfree.2 x hx)
    obtain ⟨s1, h1, h2⟩ := takeOrders_ok ht hb _ hm hsub
    have hm1 := takeOrders_mid (fun l hl => (hall l hl).1) _ hm h1
    have hf : s1.free = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
      have hn := hm1.blocks.nodup_iff.mp (blocks_nodup hm1.inv)
      have := hb.subset (h2 x (hm1.blocks.symm.subset (List.mem_append_right _ hx)))
      exact (List.nodup_append.mp hn).2.2 x this x hx rfl
    refine ⟨freeLeaves s1 list, ?_⟩
    unfold fromAllBlocks
    rw [e]
    simp only
    rw [ite_eq_left (by simpa using hall), h1]
    simp only
    rw [ite_eq_left hf]

/-- **The blocks of a tree give that tree back,** divided ones included, in whatever order they
are listed, if its live blocks are marked held and its free blocks are not. How the divided
blocks are marked does not matter. This is for every state that satisfies the invariant, so for
every one that can be reached. -/
theorem fromAllBlocks_blocks {s : State} (hs : s.Invariant) {list : List Leaf}
    (hb : s.blocks.Perm (list.map (·.block))) (hl : ∀ b ∈ s.live, ⟨b, true⟩ ∈ list)
    (hf : ∀ b ∈ s.free, ⟨b, false⟩ ∈ list) : fromAllBlocks s.config list = .ok s := by
  obtain ⟨t, e⟩ := (fromAllBlocks_accepts_iff s.config list).mpr ⟨s, hs, rfl, hb⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := fromAllBlocks_spec e
  have hbt := h3.trans hb.symm
  have hleaf : ∀ b, (b ∈ t.live ∨ b ∈ t.free) ↔ (b ∈ s.live ∨ b ∈ s.free) := by
    intro b
    constructor
    · intro h
      have hm : b ∈ t.blocks := h.elim (fun h => leaf_mem_blocks (.inl h)) fun h => leaf_mem_blocks (.inr h)
      refine (leaf_iff hs (hbt.subset hm)).mpr fun c hc => ?_
      exact (leaf_iff h1 hm).mp h c (hbt.symm.subset hc)
    · intro h
      have hm : b ∈ s.blocks := h.elim (fun h => leaf_mem_blocks (.inl h)) fun h => leaf_mem_blocks (.inr h)
      refine (leaf_iff h1 (hbt.symm.subset hm)).mpr fun c hc => ?_
      exact (leaf_iff hs hm).mp h c (hbt.subset hc)
  have ne : ∀ {t : State}, t.Invariant → t.live.Nodup ∧ t.free.Nodup := fun ht =>
    ⟨(live_pairwise ht).imp fun {x y} h e => by
      subst e; have := x.size_pos; unfold Block.Disjoint Block.stop at h; omega,
    (free_pairwise ht).imp fun {x y} h e => by
      subst e; have := x.size_pos; unfold Block.Before Block.stop at h; omega⟩
  have apart : ∀ {t : State}, t.Invariant → ∀ b, b ∈ t.live → b ∉ t.free := by
    intro t ht b h1 h2
    have := free_disjoint_live ht h2 h1
    have := b.size_pos
    unfold Block.Disjoint Block.stop at *; omega
  have sl : ∀ b, b ∈ s.live → b ∈ t.live := fun b h =>
    (h4 b).mpr ⟨hl b h, by
      have hm := leaf_mem_blocks (.inl h)
      intro l hl' hi
      exact (leaf_iff hs hm).mp (.inl h) _ (hb.symm.subset (List.mem_map.mpr ⟨l, hl', rfl⟩)) hi⟩
  have sf : ∀ b, b ∈ s.free → b ∈ t.free := fun b h =>
    (h5 b).mpr ⟨hf b h, by
      have hm := leaf_mem_blocks (.inr h)
      intro l hl' hi
      exact (leaf_iff hs hm).mp (.inr h) _ (hb.symm.subset (List.mem_map.mpr ⟨l, hl', rfl⟩)) hi⟩
  rw [e, eq_of_leaves h1 hs h2
    ((List.perm_ext_iff_of_nodup (ne h1).1 (ne hs).1).mpr fun b =>
      ⟨fun h => ((hleaf b).mp (.inl h)).resolve_right fun h' => apart h1 b h (sf b h'), sl b⟩)
    ((List.perm_ext_iff_of_nodup (ne h1).2 (ne hs).2).mpr fun b =>
      ⟨fun h => ((hleaf b).mp (.inr h)).resolve_left fun h' => apart h1 b (sl b h') h, sf b⟩)]

end Cada.BlockTree

namespace Cada.Core.BlockTree

open Cada.BlockTree (State fromAllBlocks)

/-! ## The running core -/

/-- **The blocks of a tree give that tree back,** in the running core. Here `s` is any tree
that can be reached, and `p` a new one over the same roots. -/
theorem rebuildBlocks_restores (n : UInt64) (c : Leaves n) (p : BlockTree) {s : State}
    (hs : s.Invariant) (hp : Cada.BlockTree.start s.config = .ok p.state)
    (hb : s.blocks.Perm ((listed c.mem n.toNat).map (·.block)))
    (hl : ∀ b ∈ s.live, ⟨b, true⟩ ∈ listed c.mem n.toNat)
    (hf : ∀ b ∈ s.free, ⟨b, false⟩ ∈ listed c.mem n.toNat) :
    (rebuildBlocks n c p).mem.read 0 = 0 ∧ (rebuildBlocks n c p).state = s := by
  have h := rebuildBlocks_eq n c p hp
  rw [Cada.BlockTree.fromAllBlocks_blocks hs hb hl hf] at h
  exact h

end Cada.Core.BlockTree
