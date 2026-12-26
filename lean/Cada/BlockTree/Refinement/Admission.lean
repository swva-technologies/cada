-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Refinement.Steps

/-!
# Placement, admission, and what dividing blocks costs

`place_spec` and `fits_ok` say what an accepted placement gives and when `fits` says yes.

For a grant, every block of the tree is one kernel object: a split makes two and a merge
deletes two. So a caller that must not run out of objects or of places to name them needs
three facts, and they are proved here.

* **What there is.** `State.blocks` lists every block: two for each divided block and one
  for each root. `commit_nodes` says how each step changes that. That any two are nested or
  share no byte is `blocks_nested`, in `Theorems`.
* **The most there can be.** `nodes_le` bounds the divided blocks by the configuration.
* **What a request needs.** `splits` gives the exact number of splits that a list of
  demands takes. While the demands are driven through the kernel one after another, no merge
  is asked for and the number still to make goes down by one with each split.
-/

namespace Cada

namespace BlockTree

/-! ## Largest first never gets stuck -/

/-- What `takeAll` returns when it succeeds. -/
theorem takeAll_ok : ∀ {demands : List Demand} {s s' : State} {placed : List (Demand × Block)},
    s.Invariant → takeAll s demands = .ok (placed, s') →
    placed.map (·.1) = demands ∧ (∀ p ∈ placed, p.2.order = p.1.order ∧ s.minOrder ≤ p.1.order) ∧
      s'.Invariant ∧ s'.config = s.config ∧ s'.live.Perm (placed.map (·.2) ++ s.live) := by
  intro demands
  induction demands with
  | nil =>
    intro s s' placed hs h
    simp only [takeAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp, hs, rfl, by simp⟩
  | cons d rest ih =>
    intro s s' placed hs h
    have ht := take_spec hs d.order
    unfold takeAll at h
    split at h
    · cases h
    · rename_i b s₁ e
      rw [e] at ht
      obtain ⟨h1, h2, -, h3, h4, h5⟩ := ht
      split at h
      · cases h
      · rename_i placed' s₂ e'
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨g1, g2, g3, g4, g5⟩ := ih h3 e'
        have hm : s₁.minOrder = s.minOrder := congrArg Config.minOrder h4
        refine ⟨by simp [g1], fun p hp => ?_, g3, g4.trans h4, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨h2, h1⟩
          · rw [← hm]; exact g2 p hp
        · refine g5.trans ((List.Perm.append_left _ h5).trans ?_)
          simp

/-- What a successful `place` hands back: every demand once, each with a block
of its order, all of them live, disjoint and inside the roots. -/
theorem place_spec {c : Config} {demands : List Demand} {placed : List (Demand × Block)}
    {s : State} (h : place c demands = .ok (placed, s)) :
    (placed.map (·.1)).Perm demands ∧ (∀ p ∈ placed, p.2.order = p.1.order) ∧
      s.Invariant ∧ s.config = c ∧ s.live.Perm (placed.map (·.2)) := by
  unfold place at h
  split at h
  · cases h
  · rename_i s₀ hst
    obtain ⟨hinv, hcfg, hlive⟩ := start_spec hst
    obtain ⟨h1, h2, h3, h4, h5⟩ := takeAll_ok hinv h
    exact ⟨h1 ▸ List.mergeSort_perm .., fun p hp => (h2 p hp).1, h3, h4.trans hcfg,
      by simpa [hlive] using h5⟩

open Tree

/-! ## Room -/

/-- Blocks inside disjoint roots are disjoint. -/
theorem disjoint_of_roots {s : State} (hs : s.Invariant) {p q : Block × Tree} (hp : p ∈ s.roots)
    (hq : q ∈ s.roots) {a b : Block} (ha : a.Inside p.1) (hb : b.Inside q.1) :
    p = q ∨ a.Disjoint b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  have hpw := List.pairwise_iff_getElem.mp (roots_pairwise hs)
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact .inr (.symm (.mono hb (.symm (.mono ha (hpw i j hi hj h)))))
  · subst h; exact .inl rfl
  · exact .inr (.symm (.mono hb (.symm (.mono ha (hpw j i hj hi h).symm))))

/-! ## Admission -/

theorem fits_ok {s : State} {demands : List Demand} : fits s demands = .ok () ↔
    ∀ d ∈ demands, s.minOrder ≤ d.order ∧ demandBytes d.order demands ≤ s.roomBytes d.order := by
  unfold fits
  split
  · rename_i h
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨d, hd, h⟩ := h
    simp only [reduceCtorEq, false_iff]
    exact fun h' => absurd (h' d hd).1 (by omega)
  · rename_i h
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at h
    split
    · rename_i h'
      simp only [List.all_eq_true, decide_eq_true_eq] at h'
      simp only [true_iff]
      exact fun d hd => ⟨by have := h d hd; omega, h' d hd⟩
    · rename_i h'
      simp only [List.all_eq_true, decide_eq_true_eq] at h'
      simp only [reduceCtorEq, false_iff]
      exact fun h'' => h' fun d hd => (h'' d hd).2

theorem demandBytes_cons (k : Nat) (d : Demand) (ds : List Demand) :
    demandBytes k (d :: ds) = (if k ≤ d.order then 2 ^ d.order else 0) + demandBytes k ds := by
  by_cases h : k ≤ d.order <;> simp [demandBytes, h]

end BlockTree

end Cada

namespace Cada.BlockTree

namespace Tree

theorem blocks_length (t : Tree) : ∀ {base o : Nat},
    (t.blocks base o).length = 2 * t.nodes + 1 := by
  induction t with
  | free | live => intros; rfl
  | node l u ihl ihu =>
    intro base o
    simp only [blocks, List.length_cons, List.length_append, ihl, ihu, nodes]; omega

/-- An update rewrites the blocks of one subtree in place. -/
theorem update_blocks {target : Block} {f : Tree → Option Tree} (t : Tree) :
    ∀ {base o : Nat} {t' : Tree}, t.update target f base o = some t' →
    ∃ v v', f v = some v' ∧ ∃ l₁ l₂,
      t.blocks base o = l₁ ++ v.blocks target.offset target.order ++ l₂ ∧
      t'.blocks base o = l₁ ++ v'.blocks target.offset target.order ++ l₂ := by
  induction t with
  | free | live =>
    intro base o t' h
    unfold update at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, _, h, [], [], by simp⟩
    · cases h
  | node l u ihl ihu =>
    intro base o t' h
    unfold update at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, _, h, [], [], by simp⟩
    · dsimp only at h
      split at h
      · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨v, v', hf, a, b, h1, h2⟩ := ihl hl'
        exact ⟨v, v', hf, ⟨base, o⟩ :: a, b ++ u.blocks (base + 2 ^ (o - 1)) (o - 1),
          by simp [blocks, h1], by simp [blocks, h2]⟩
      · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨v, v', hf, a, b, h1, h2⟩ := ihu hu'
        exact ⟨v, v', hf, ⟨base, o⟩ :: (l.blocks base (o - 1) ++ a), b,
          by simp [blocks, h1], by simp [blocks, h2]⟩

end Tree

/-! ## Every block there is -/

/-- Two blocks for each divided one, and the roots. -/
theorem blocks_length (s : State) : s.blocks.length = 2 * s.nodes + s.roots.length := by
  unfold State.blocks State.nodes
  induction s.roots with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.length_append, Tree.blocks_length, ih, List.map_cons,
      List.sum_cons, List.length_cons]; omega

theorem updateRoots_blocks {target : Block} {f : Tree → Option Tree} :
    ∀ {rs rs' : List (Block × Tree)}, updateRoots target f rs = some rs' →
    ∃ v v', f v = some v' ∧ ∃ l₁ l₂,
      (rs.flatMap fun (r, t) => t.blocks r.offset r.order) =
        l₁ ++ v.blocks target.offset target.order ++ l₂ ∧
      (rs'.flatMap fun (r, t) => t.blocks r.offset r.order) =
        l₁ ++ v'.blocks target.offset target.order ++ l₂ := by
  intro rs
  induction rs with
  | nil => intro rs' h; cases h
  | cons q rest ih =>
    intro rs' h
    obtain ⟨r, t⟩ := q
    unfold updateRoots at h
    split at h
    · rename_i t' ht
      cases h
      obtain ⟨v, v', hf, a, b, h1, h2⟩ := Tree.update_blocks t ht
      exact ⟨v, v', hf, a, b ++ rest.flatMap fun (r, t) => t.blocks r.offset r.order,
        by simp [h1], by simp [h2]⟩
    · obtain ⟨rs₁, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, v', hf, a, b, h1, h2⟩ := ih hrs
      exact ⟨v, v', hf, t.blocks r.offset r.order ++ a, b, by simp [h1], by simp [h2]⟩

/-- How an accepted step changes the set of blocks: a split adds the two halves, a merge
removes them, and nothing else changes it. -/
theorem commit_blocks {s s' : State} {step : Step} (h : commit s step = .ok s') :
    match step with
    | .split b => s'.blocks.Perm (b.lower :: b.upper :: s.blocks)
    | .merge p => s.blocks.Perm (p.lower :: p.upper :: s'.blocks)
    | _ => s'.blocks = s.blocks := by
  unfold commit at h
  split at h
  case h_2 => cases h
  rename_i roots hr
  cases h
  obtain ⟨v, v', hf, a, b, h1, h2⟩ := updateRoots_blocks hr
  change s.blocks = _ at h1
  change State.blocks { s with roots } = _ at h2
  have two : ∀ (p x y : Block), (a ++ [p, x, y] ++ b).Perm (x :: y :: (a ++ [p] ++ b)) := by
    intro p x y
    have e : a ++ [p, x, y] ++ b = (a ++ [p]) ++ x :: y :: b := by simp
    rw [e]
    exact List.perm_middle.trans (List.perm_middle.cons _)
  cases step with
  | take c | release c =>
    cases v <;> simp [Step.apply] at hf
    subst hf
    simp only [h1, h2, Tree.blocks]
  | split c =>
    cases v <;> simp [Step.apply] at hf
    obtain ⟨-, rfl⟩ := hf
    simp only [h1, h2, Tree.blocks, Step.target]
    exact two _ _ _
  | merge c =>
    have hh : v = .node .free .free ∧ v' = .free := by
      unfold Step.apply at hf; split at hf <;> simp_all
    obtain ⟨rfl, rfl⟩ := hh
    simp only [h1, h2, Tree.blocks, Step.target]
    exact two _ _ _

/-! ## How many are divided -/

theorem roots_length {s s' : State} (h : s'.config = s.config) :
    s'.roots.length = s.roots.length := by
  have := congrArg (fun c => c.roots.length) h
  simpa [State.config] using this

/-- An accepted split divides one block more, a merge one fewer, and no other step
changes the number. -/
theorem commit_nodes {s s' : State} {step : Step} (hs : s.Invariant)
    (h : commit s step = .ok s') :
    match step with
    | .split _ => s'.nodes = s.nodes + 1
    | .merge _ => s'.nodes + 1 = s.nodes
    | _ => s'.nodes = s.nodes := by
  have hr := roots_length (commit_spec hs h).2.1
  have hb := commit_blocks h
  have h1 := blocks_length s
  have h2 := blocks_length s'
  cases step with
  | take b | release b => simp only at hb ⊢; rw [hb] at h2; omega
  | split b | merge b =>
    simp only at hb ⊢
    have := hb.length_eq
    simp only [List.length_cons] at this; omega

/-- However the blocks were taken, no more than `Config.maxNodes` are divided. -/
theorem nodes_le {s : State} (hs : s.Invariant) : s.nodes ≤ s.config.maxNodes := by
  have key : ∀ rs : List (Block × Tree), (∀ q ∈ rs, q.2.WellFormed s.minOrder q.1.order) →
      (rs.map (·.2.nodes)).sum ≤
        ((rs.map (·.1)).map fun r => 2 ^ (r.order - s.minOrder) - 1).sum := by
    intro rs
    induction rs with
    | nil => intros; exact Nat.le_refl _
    | cons q rest ih =>
      intro hw
      have h1 := Tree.nodes_lt q.2 (hw q (List.mem_cons_self ..))
      have h2 := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons]; omega
  exact key s.roots fun q hq => (hs.root hq).1

/-! ## What a list of demands needs -/

theorem le_topOrder (s : State) (ds : List Demand) :
    s.config.maxOrder ≤ topOrder s ds ∧ ∀ d ∈ ds, d.order ≤ topOrder s ds := by
  unfold topOrder
  induction ds with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons a rest ih =>
    simp only [List.foldr_cons]
    refine ⟨by omega, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    · have := ih.2 d hd; omega

theorem demandsOf_zero {ds : List Demand} {k : Nat} (h : ∀ d ∈ ds, d.order < k) :
    demandsOf ds k = 0 := by
  refine List.count_eq_zero.mpr fun hk => ?_
  obtain ⟨d, hd, e⟩ := List.mem_map.mp hk
  have := h d hd; omega

theorem freeAt_zero {s : State} {k : Nat} (h : ∀ b ∈ s.free, b.order ≠ k) : s.freeAt k = 0 := by
  refine List.count_eq_zero.mpr fun hk => ?_
  obtain ⟨b, hb, e⟩ := List.mem_map.mp hk
  exact h b hb e

theorem free_order_le {s : State} (hs : s.Invariant) {b : Block} (hb : b ∈ s.free) :
    b.order ≤ s.config.maxOrder := by
  obtain ⟨-, ⟨r, hr, hi⟩, -⟩ := free_geometry hs hb
  exact Nat.le_trans (Block.Inside.order_le hi) (Config.le_maxOrder hr)

/-- Above every root and demand, blocks to divide stay wanted, or stay unwanted. -/
theorem splitsAt_above {s : State} (hs : s.Invariant) {ds : List Demand} {t : Nat}
    (ht : topOrder s ds < t) : ∀ n, splitsAt s ds (t + n) = 0 ↔ splitsAt s ds t = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := le_topOrder s ds
    have hd : demandsOf ds (t + n) = 0 := demandsOf_zero fun d hd => by have := h2 d hd; omega
    have hf : s.freeAt (t + n) = 0 := freeAt_zero fun b hb e => by
      have := free_order_le hs hb; omega
    rw [← ih, ← Nat.add_assoc]
    simp only [splitsAt, hd, hf]; omega

theorem sum_range_succ (f : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  simp [List.range_succ]

/-- `splits`, with any limit that is no root's and no demand's order. -/
theorem splits_ok {s : State} (hs : s.Invariant) {ds : List Demand} {t : Nat}
    (ht : topOrder s ds ≤ t) (n : Nat) : splits s ds = .ok n ↔
      (∀ d ∈ ds, s.minOrder ≤ d.order) ∧ splitsAt s ds (t + 1) = 0 ∧
        n = ((List.range (t + 1)).map (splitsAt s ds)).sum := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ht
  have habove := splitsAt_above hs (Nat.lt_succ_self (topOrder s ds))
  have hz := habove e
  rw [show (topOrder s ds).succ + e = topOrder s ds + e + 1 by omega] at hz
  have hsum : splitsAt s ds (topOrder s ds + 1) = 0 → ∀ e,
      ((List.range (topOrder s ds + e + 1)).map (splitsAt s ds)).sum =
        ((List.range (topOrder s ds + 1)).map (splitsAt s ds)).sum := by
    intro h0 e
    induction e with
    | zero => rfl
    | succ e ih =>
      have := (habove e).mpr h0
      rw [show topOrder s ds + (e + 1) + 1 = topOrder s ds + e + 1 + 1 by omega, sum_range_succ,
        ih, show topOrder s ds + e + 1 = (topOrder s ds).succ + e by omega, this]; rfl
  unfold splits
  split
  · rename_i h
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨d, hd, h⟩ := h
    simp only [reduceCtorEq, false_iff]
    exact fun h' => absurd (h'.1 d hd) (by omega)
  · rename_i h
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, Nat.not_lt] at h
    split
    · rename_i h0
      rw [hz, hsum h0 e, Except.ok.injEq]
      exact ⟨fun hn => ⟨h, h0, hn.symm⟩, fun hn => hn.2.2.symm⟩
    · rename_i h0
      simp only [reduceCtorEq, false_iff]
      exact fun h' => h0 (hz.mp h'.2.1)

theorem splits_nil {s : State} (hs : s.Invariant) : splits s [] = .ok 0 := by
  have h : ∀ k, splitsAt s [] k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [splitsAt, demandsOf, ih, List.map_nil, List.count_nil]; omega
  refine (splits_ok hs (Nat.le_refl _) 0).mpr ⟨by simp, h _, ?_⟩
  rw [show splitsAt s [] = fun _ => 0 from funext h]
  generalize topOrder s [] + 1 = n
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]

theorem demandsOf_cons (d : Demand) (ds : List Demand) (k : Nat) :
    demandsOf (d :: ds) k = demandsOf ds k + if d.order = k then 1 else 0 := by
  simp [demandsOf, List.count_cons]

/-- Where a demand finds no free block, blocks of every larger order must be divided. -/
theorem splitsAt_pos {s : State} {ds : List Demand} {k j : Nat} (hd : 0 < demandsOf ds k)
    (hf : ∀ i, k ≤ i → i < j → s.freeAt i = 0) : ∀ i, k < i → i ≤ j → 0 < splitsAt s ds i := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro h1 h2
    have h3 := hf i (by omega) (by omega)
    simp only [splitsAt, h3]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with rfl | h
    · omega
    · have := ih h (by omega); omega

/-- Taking a free block for a demand of its order leaves the same splits to make. -/
theorem splitsAt_take {s s' : State} {d : Demand} {ds : List Demand} {b : Block}
    (hb : b.order = d.order) (hf : s.free.Perm (b :: s'.free)) :
    ∀ k, splitsAt s' ds k = splitsAt s (d :: ds) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : s.freeAt k = s'.freeAt k + if d.order = k then 1 else 0 := by
      rw [State.freeAt, (hf.map (·.order)).count_eq k]
      simp [State.freeAt, List.count_cons, hb]
    simp only [splitsAt, demandsOf_cons, h1, ih]
    split <;> omega

/-- Dividing the smallest block that is large enough for a demand takes one from the
splits to make. -/
theorem splitsAt_split {s s' : State} {ds : List Demand} {b : Block} {k : Nat} {rest : List Block}
    (hd : 0 < demandsOf ds k) (hk : k < b.order) (hn : ∀ i, k ≤ i → i < b.order → s.freeAt i = 0)
    (h1 : s.free.Perm (b :: rest)) (h2 : s'.free.Perm (b.lower :: b.upper :: rest)) :
    ∀ i, splitsAt s ds i = splitsAt s' ds i + if i = b.order then 1 else 0 := by
  have hpos := splitsAt_pos hd hn
  have hf : ∀ i, s'.freeAt i + (if i = b.order then 1 else 0) =
      s.freeAt i + if i + 1 = b.order then 2 else 0 := by
    intro i
    rw [State.freeAt, State.freeAt, (h1.map (·.order)).count_eq i, (h2.map (·.order)).count_eq i]
    simp only [List.map_cons, List.count_cons, Block.lower, Block.upper, beq_iff_eq]
    by_cases h3 : i = b.order
    · have : ¬ b.order - 1 = b.order := by omega
      subst h3; simp [this]
    · by_cases h4 : i + 1 = b.order
      · have : b.order - 1 = i := by omega
        simp [h3, h4, this, Ne.symm h3]
      · have : ¬ b.order - 1 = i := by omega
        simp [h3, h4, this, Ne.symm h3]
  intro i
  induction i with
  | zero => simp only [splitsAt]; split <;> omega
  | succ i ih =>
    have hfi := hf i
    simp only [splitsAt]
    by_cases h : i + 1 = b.order
    · have h0 := hn i (by omega) (by omega)
      have hneed : 0 < demandsOf ds i + splitsAt s ds i := by
        rcases Nat.eq_or_lt_of_le (show k ≤ i by omega) with rfl | hlt
        · omega
        · have := hpos i hlt (by omega); omega
      rw [ite_eq_left h]
      rw [ite_eq_left h, ite_eq_right (show ¬ i = b.order by omega)] at hfi
      rw [ite_eq_right (show ¬ i = b.order by omega)] at ih
      omega
    · rw [ite_eq_right h]
      rw [ite_eq_right h] at hfi
      by_cases h' : i = b.order
      · rw [ite_eq_left h'] at hfi ih; omega
      · rw [ite_eq_right h'] at hfi ih
        rw [show s'.freeAt i = s.freeAt i by omega, show splitsAt s' ds i = splitsAt s ds i by omega]
        rfl

theorem sum_range_bump {f g : Nat → Nat} {j : Nat}
    (h : ∀ i, f i = g i + if i = j then 1 else 0) : ∀ n, ((List.range n).map f).sum =
      ((List.range n).map g).sum + if j < n then 1 else 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, h n]
    split <;> split <;> split <;> omega

theorem topOrder_congr {s s' : State} (h : s'.config = s.config) (ds : List Demand) :
    topOrder s' ds = topOrder s ds := by unfold topOrder; rw [h]

/-! ## Taking the demands -/

/-- After a yes, the step planned for a demand can be made. It is a take, and then the
other demands need the same number of splits, or a split, and then all of them need one
fewer. It is never a merge. -/
theorem splits_step {s : State} (hs : s.Invariant) {d : Demand} {ds : List Demand} {n : Nat}
    (h : splits s (d :: ds) = .ok n) :
    (∃ b s', plan s d.order = .ok (.take b) ∧ commit s (.take b) = .ok s' ∧
      b.order = d.order ∧ splits s' ds = .ok n) ∨
    ∃ b s' m, plan s d.order = .ok (.split b) ∧ commit s (.split b) = .ok s' ∧
      n = m + 1 ∧ splits s' (d :: ds) = .ok m := by
  obtain ⟨h1, h2, h3⟩ := (splits_ok hs (Nat.le_refl _) n).mp h
  have hmin := h1 d (List.mem_cons_self ..)
  have htop := (le_topOrder s (d :: ds)).2 d (List.mem_cons_self ..)
  have hd : 0 < demandsOf (d :: ds) d.order := by rw [demandsOf_cons, ite_eq_left rfl]; omega
  rcases hb : bestFit d.order s.free with _ | b
  · exfalso
    have hn := bestFit_none.mp hb
    have := splitsAt_pos (s := s) (j := topOrder s (d :: ds) + 1) hd
      (fun i hi _ => freeAt_zero fun c hc e => hn c hc (by omega)) _
      (Nat.lt_succ_of_le htop) (Nat.le_refl _)
    rw [Nat.succ_eq_add_one] at this; omega
  · obtain ⟨hmem, hkb, hleast⟩ := bestFit_some hb
    have hle := Nat.le_trans (free_order_le hs hmem) (le_topOrder s (d :: ds)).1
    by_cases hbk : b.order = d.order
    · have hp : plan s d.order = .ok (.take b) := by
        unfold plan
        rw [ite_eq_right (by omega), hb]
        simp only [ite_eq_left hbk]
      obtain ⟨s', hc⟩ := (take_step_accepts_iff hs b).mpr hmem
      obtain ⟨hs', hcfg, -, hfree⟩ := commit_spec hs hc
      refine .inl ⟨b, s', hp, hc, hbk, ?_⟩
      have hm : s'.minOrder = s.minOrder := congrArg Config.minOrder hcfg
      have ht : topOrder s' ds ≤ topOrder s (d :: ds) := by
        rw [topOrder_congr hcfg]; simp only [topOrder, List.foldr_cons]; omega
      have he := funext (splitsAt_take (ds := ds) hbk hfree)
      refine (splits_ok hs' ht n).mpr ⟨fun e he => ?_, ?_, ?_⟩
      · rw [hm]; exact h1 e (List.mem_cons_of_mem _ he)
      · rw [he]; exact h2
      · rw [he]; exact h3
    · have hp : plan s d.order = .ok (.split b) := by
        unfold plan
        rw [ite_eq_right (by omega), hb]
        simp only [ite_eq_right hbk]
      obtain ⟨s', hc⟩ := (split_accepts_iff hs b).mpr ⟨hmem, by omega⟩
      obtain ⟨hs', hcfg, -, -, rest, hf1, hf2⟩ := commit_spec hs hc
      have hbump := splitsAt_split hd (by omega) (fun i h1 h2 => freeAt_zero fun c hc e => by
        have := hleast c hc (by omega); omega) hf1 hf2
      have hm : s'.minOrder = s.minOrder := congrArg Config.minOrder hcfg
      have hsum := sum_range_bump hbump (topOrder s (d :: ds) + 1)
      rw [ite_eq_left (by omega)] at hsum
      refine .inr ⟨b, s', _, hp, hc, h3.trans hsum,
        (splits_ok hs' (Nat.le_of_eq (topOrder_congr hcfg _)) _).mpr ⟨?_, ?_, rfl⟩⟩
      · rw [hm]; exact h1
      · have := hbump (topOrder s (d :: ds) + 1); omega

/-- After a yes, any one of the demands can be driven through the kernel, and whatever the
kernel answers, no merge is asked for. However the loop ends, the splits it made and the
`m` that are still needed add up to `n`, so there are never more than `s.nodes + n`
divided blocks. -/
theorem splits_drive {κ : Type} (call : κ → Step → κ × Bool) (x : κ) {s : State}
    (hs : s.Invariant) {d : Demand} {rest : List Demand} {n : Nat}
    (h : splits s (d :: rest) = .ok n) :
    let r := drive call d.order (s.config.stepBound d.order) x s
    (∀ step ∈ r.trace, ∀ p, step ≠ .merge p) ∧ ∃ m, r.state.nodes + m = s.nodes + n ∧
      ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ splits r.state rest = .ok m) ∨
        ∃ step, r.result = .error (.failed step) ∧ splits r.state (d :: rest) = .ok m) := by
  have key : ∀ {fuel : Nat} {x : κ} {s : State} {n : Nat}, s.Invariant →
      s.distance d.order < fuel → splits s (d :: rest) = .ok n →
      let r := drive call d.order fuel x s
      (∀ step ∈ r.trace, ∀ p, step ≠ .merge p) ∧ ∃ m, r.state.nodes + m = s.nodes + n ∧
        ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ splits r.state rest = .ok m) ∨
          ∃ step, r.result = .error (.failed step) ∧ splits r.state (d :: rest) = .ok m) := by
    intro fuel
    induction fuel with
    | zero => intro x s n _ h; omega
    | succ fuel ih =>
      intro x s n hs hd h
      rcases splits_step hs h with ⟨b, s', hp, hc, hb, h'⟩ | ⟨b, s', m, hp, hc, hn, h'⟩
      · rcases hk : call x (.take b) with ⟨x', _ | _⟩
        · simp only [drive, hp, hk]
          exact ⟨by simp, n, rfl, .inr ⟨_, rfl, h⟩⟩
        · simp only [drive, hp, hk, hc]
          have := commit_nodes hs hc
          simp only at this
          exact ⟨by simp, n, by rw [this], .inl ⟨b, rfl, hb, h'⟩⟩
      · rcases hk : call x (.split b) with ⟨x', _ | _⟩
        · simp only [drive, hp, hk]
          exact ⟨by simp, n, rfl, .inr ⟨_, rfl, h⟩⟩
        · obtain ⟨t, ht, hstep⟩ := plan_progress hs hp
          rw [hc] at ht
          cases ht
          have hlt := (hstep.resolve_left (by simp)).2.1
          have hnodes := commit_nodes hs hc
          simp only at hnodes
          obtain ⟨g1, m', g2, g3⟩ := ih (x := x') (commit_spec hs hc).1 (by omega) h'
          simp only [drive, hp, hk, hc]
          refine ⟨fun step hs => ?_, m', by omega, g3⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · intro p e; cases e
          · exact g1 step hs
  exact key hs (distance_lt hs d.order) h

/-- After a yes, the demands can be taken in the order given, whatever it is, and exactly
`n` blocks more are divided then. -/
theorem splits_takeAll : ∀ {ds : List Demand} {s : State} {n : Nat}, s.Invariant →
    splits s ds = .ok n → ∃ placed s', takeAll s ds = .ok (placed, s') ∧
      s'.nodes = s.nodes + n := by
  intro ds
  induction ds with
  | nil =>
    intro s n hs h
    rw [splits_nil hs] at h
    cases h
    exact ⟨[], s, rfl, rfl⟩
  | cons d rest ih =>
    intro s n hs h
    have hinv := (drive_spec (fun _ _ => ((), true)) d.order (x := ()) hs
      (distance_lt hs d.order)).1
    have hspec := drive_finishes (fun _ _ => ((), true)) () hs d.order
    obtain ⟨-, m, h1, h2⟩ := splits_drive (fun _ _ => ((), true)) () hs h
    rcases h2 with ⟨b, h2, -, h3⟩ | ⟨step, h2, -⟩
    · obtain ⟨placed, s', h4, h5⟩ := ih hinv h3
      refine ⟨(d, b) :: placed, s', ?_, by omega⟩
      have : take s d.order = .ok (b, (drive (fun _ _ => ((), true)) d.order
          (s.config.stepBound d.order) () s).state) := by unfold take; simp only [h2]
      simp only [takeAll, this, h4]
    · exfalso
      have := (drive_spec (fun _ _ => ((), true)) d.order (x := ()) hs
        (distance_lt hs d.order)).2.2.2
      rw [h2] at this
      obtain ⟨⟨_, _, h⟩, -⟩ := this
      cases h

end Cada.BlockTree
