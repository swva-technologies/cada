-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Cheapest.Impl
import Cada.BlockTree.Refinement.Calls

/-!
# The cheapest block: what the specification's calls and the core's loops do

`cheapest_spec` says that no other block of that order takes fewer merges, and
`stepAt_isOk_iff` when there is a next step. `cheapFrom_spec` says what the core's search
finds.
-/

namespace Cada.BlockTree

namespace Tree

/-! ## The block around another -/

/-- An aligned block of the order of the tree or less, inside it. -/
theorem half_of {base o : Nat} {b : Block} (hd : 2 ^ o ∣ base) (hb : Within 0 base o b)
    (hlt : b.order < o) :
    (b.offset < base + 2 ^ (o - 1) ∧ Within 0 base (o - 1) b) ∨
      (¬ b.offset < base + 2 ^ (o - 1) ∧ Within 0 (base + 2 ^ (o - 1)) (o - 1) b) := by
  have h2 := two_pow_pred (o := o) (by omega)
  have := Nat.two_pow_pos b.order
  unfold Within at *
  rcases aligned_in_half hd hb.2.2.1 hlt with h | h
  · exact .inl ⟨by omega, by omega, h, hb.2.2.1, by omega, by omega⟩
  · exact .inr ⟨by omega, h, by omega, hb.2.2.1, by omega, by omega⟩

/-- The block around `b` contains it, is one of the tree, and is a leaf or `b` itself. The
live blocks of the tree are those inside it and others that share no byte with it. -/
theorem around_spec {m : Nat} {b : Block} (t : Tree) : ∀ {base o : Nat} {a : Block} {v : Tree},
    t.WellFormed m o → 2 ^ o ∣ base → Within 0 base o b → t.around b base o = (a, v) →
    Within 0 base o a ∧ Within 0 a.offset a.order b ∧ v.WellFormed m a.order ∧
      (a.order = b.order ∨ v = free ∨ v = live) ∧
      (∀ x ∈ v.liveBlocks a.offset a.order, x ∈ t.liveBlocks base o) ∧
      (∀ x ∈ v.freeBlocks a.offset a.order, x ∈ t.freeBlocks base o) ∧
      ∀ x ∈ t.liveBlocks base o, x ∈ v.liveBlocks a.offset a.order ∨ a.Disjoint x := by
  induction t with
  | free | live =>
    intro base o a v hw hd hb h
    simp only [around_free, around_live] at h
    cases h
    exact ⟨⟨Nat.le_refl _, Nat.le_refl _, hd, Nat.zero_le _, Nat.le_refl _⟩, hb, hw, by simp,
      fun _ h => h, fun _ h => h, fun _ h => .inl h⟩
  | node l u ihl ihu =>
    intro base o a v hw hd hb h
    by_cases ho : o = b.order
    · rw [around_order _ ho] at h
      cases h
      exact ⟨⟨Nat.le_refl _, Nat.le_refl _, hd, Nat.zero_le _, Nat.le_refl _⟩, hb, hw, .inl ho,
        fun _ h => h, fun _ h => h, fun _ h => .inl h⟩
    · obtain ⟨h0, hl, hu⟩ := hw
      have hdl := two_pow_dvd_pred hd
      have hdu := dvd_upper hd
      have weak : ∀ {b' : Nat} {x : Block}, Within m b' (o - 1) x → Within 0 b' (o - 1) x :=
        fun h => ⟨h.1, h.2.1, h.2.2.1, Nat.zero_le _, h.2.2.2.2⟩
      rcases half_of hd hb (by have := hb.2.2.2.2; omega) with ⟨hlt, hb'⟩ | ⟨hlt, hb'⟩
      · rw [around_lower ho hlt] at h
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ihl hl hdl hb' h
        refine ⟨h1.lower (by omega), h2, h3, h4,
          fun x hx => List.mem_append.mpr (.inl (h5 x hx)),
          fun x hx => List.mem_append.mpr (.inl (h6 x hx)), fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact h7 x hx
        · exact .inr (halves_disjoint h1 (weak (live_within u hu hdu x hx)))
      · rw [around_upper ho hlt] at h
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ihu hu hdu hb' h
        refine ⟨h1.upper (by omega), h2, h3, h4,
          fun x hx => List.mem_append.mpr (.inr (h5 x hx)),
          fun x hx => List.mem_append.mpr (.inr (h6 x hx)), fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact .inr (halves_disjoint (weak (live_within l hl hdl x hx)) h1).symm
        · exact h7 x hx

/-- A free block that contains `b` is the one around it. -/
theorem around_of_free {m : Nat} {b f : Block} (t : Tree) : ∀ {base o : Nat},
    t.WellFormed m o → 2 ^ o ∣ base → Within 0 base o b → f ∈ t.freeBlocks base o →
    Within 0 f.offset f.order b → t.around b base o = (f, free) := by
  induction t with
  | live => intro base o _ _ _ h; simp [freeBlocks] at h
  | free => intro base o _ _ _ h _; rw [around_free]; simp [freeBlocks] at h; rw [h]
  | node l u ihl ihu =>
    intro base o ⟨h0, hl, hu⟩ hd hb h hf
    have hdl := two_pow_dvd_pred hd
    have hdu := dvd_upper hd
    have hs := Nat.two_pow_pos b.order
    have ho : b.order < o := by
      have := hf.2.2.2.2
      rcases List.mem_append.mp h with h | h
      · have := (free_within l hl hdl f h).2.2.2.2; omega
      · have := (free_within u hu hdu f h).2.2.2.2; omega
    rcases half_of hd hb ho with ⟨hlt, hb'⟩ | ⟨hlt, hb'⟩ <;>
      rcases List.mem_append.mp h with h | h
    · rw [around_lower (by omega) hlt]; exact ihl hl hdl hb' h hf
    · have := (free_within u hu hdu f h).1; have := hf.1; omega
    · have := (free_within l hl hdl f h).2.1; have := hf.2.1; omega
    · rw [around_upper (by omega) hlt]; exact ihu hu hdu hb' h hf

/-! ## Every region that could be made free -/

theorem freeable_iff {m k : Nat} {p : Block} {n : Nat} (t : Tree) : ∀ {base o : Nat},
    t.WellFormed m o → 2 ^ o ∣ base → ((p, n) ∈ t.freeable k base o ↔
      p.order = k ∧ Within 0 base o p ∧
        ∃ v, t.around p base o = (p, v) ∧ v.isFree ∧ v.nodes = n) := by
  have top : ∀ (t : Tree) {base o : Nat}, o = k → 2 ^ o ∣ base →
      ((p, n) ∈ t.freeable k base o ↔ p.order = k ∧ Within 0 base o p ∧
        ∃ v, t.around p base o = (p, v) ∧ v.isFree ∧ v.nodes = n) := by
    intro t base o ho hd
    unfold freeable
    rw [ite_eq_left ho]
    constructor
    · intro h
      split at h
      · rename_i hf
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨ho, ⟨Nat.le_refl _, Nat.le_refl _, hd, Nat.zero_le _, Nat.le_refl _⟩, t,
          around_order _ rfl, hf, rfl⟩
      · cases h
    · rintro ⟨h1, h2, v, h3, h4, rfl⟩
      rw [around_order _ (by omega)] at h3
      cases h3
      rw [ite_eq_left h4]; exact List.mem_singleton.mpr rfl
  induction t with
  | free | live =>
    intro base o hw hd
    by_cases ho : o = k
    · exact top _ ho hd
    · unfold freeable
      rw [ite_eq_right ho]
      constructor
      · intro h; cases h
      · rintro ⟨h1, h2, v, h3, -⟩
        simp only [around_free, around_live, Prod.mk.injEq] at h3
        rw [← h3.1] at h1; exact absurd h1 ho
  | node l u ihl ihu =>
    intro base o hw hd
    by_cases ho : o = k
    · exact top _ ho hd
    · obtain ⟨h0, hl, hu⟩ := hw
      have hdl := two_pow_dvd_pred hd
      have hdu := dvd_upper hd
      have hs := Nat.two_pow_pos p.order
      unfold freeable
      rw [ite_eq_right ho]
      simp only [List.mem_append]
      rw [ihl hl hdl, ihu hu hdu]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · refine ⟨h1, h2.lower (by omega), ?_⟩
          rw [around_lower (by omega) (by have := h2.2.1; omega)]; exact h3
        · refine ⟨h1, h2.upper (by omega), ?_⟩
          rw [around_upper (by omega) (by have := h2.1; omega)]; exact h3
      · rintro ⟨h1, h2, h3⟩
        rcases half_of hd h2 (by have := h2.2.2.2.2; omega) with ⟨hlt, hb'⟩ | ⟨hlt, hb'⟩
        · rw [around_lower (by omega) hlt] at h3; exact .inl ⟨h1, hb', h3⟩
        · rw [around_upper (by omega) hlt] at h3; exact .inr ⟨h1, hb', h3⟩

theorem nodes_pos {t : Tree} (hf : t.isFree = true) (h : t ≠ free) : 0 < t.nodes := by
  cases t with
  | free => exact absurd rfl h
  | live => simp [isFree] at hf
  | node l u => simp [nodes]

end Tree

open Tree

/-! ## Over the roots -/

theorem State.around_eq {s : State} (hs : s.Invariant) {b : Block} {p : Block × Tree}
    (hp : p ∈ s.roots) (hb : b.Inside p.1) :
    s.around b = some (p.2.around b p.1.offset p.1.order) := by
  have key : ∀ (rs : List (Block × Tree)), rs.Pairwise (fun p q => p.1.Disjoint q.1) → p ∈ rs →
      (rs.findSome? fun (r, t) =>
        if b.Inside r then some (t.around b r.offset r.order) else none) =
        some (p.2.around b p.1.offset p.1.order) := by
    intro rs hw hp
    induction rs with
    | nil => cases hp
    | cons q rest ih =>
      rw [List.findSome?_cons]
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [hb]
      · have hq : ¬ b.Inside q.1 := by
          intro hq
          have := (List.pairwise_cons.mp hw).1 p hp
          have := b.size_pos
          simp only [Block.Disjoint, Block.Inside, Block.stop] at *; omega
        simp only [hq, ite_false]
        exact ih (List.pairwise_cons.mp hw).2 hp
  exact key _ (roots_pairwise hs) hp

theorem State.around_some {s : State} {b : Block} {x : Block × Tree} (h : s.around b = some x) :
    ∃ p ∈ s.roots, b.Inside p.1 ∧ p.2.around b p.1.offset p.1.order = x := by
  obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h
  · rename_i hb; cases h; exact ⟨p, hp, hb, rfl⟩
  · cases h

theorem within_of_inside {b r : Block} (hb : b.Aligned) (h : b.Inside r) :
    Within 0 r.offset r.order b :=
  ⟨h.1, h.2, Nat.dvd_of_mod_eq_zero hb, Nat.zero_le _, Block.Inside.order_le h⟩

/-! ## One step -/

theorem stepAt_error {s : State} {b : Block} {r : Refusal} (h : stepAt s b = .error r) :
    r = .notFree := by
  unfold stepAt at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

/-- There is a step towards `b` exactly when `b` is available, and no smaller than the
smallest block. -/
theorem stepAt_isOk_iff {s : State} (hs : s.Invariant) (b : Block) :
    (∃ step, stepAt s b = .ok step) ↔ s.Available b ∧ s.minOrder ≤ b.order := by
  constructor
  · rintro ⟨step, h⟩
    unfold stepAt at h
    split at h
    · rename_i hc
      cases hx : s.around b with
      | none => rw [hx] at h; cases h
      | some x =>
        obtain ⟨a, v⟩ := x
        have hf : v.isFree = true := by
          rw [hx] at h
          cases v with
          | free => rfl
          | live => simp [isFree] at h
          | node l u =>
            dsimp only at h
            split at h
            · assumption
            · cases h
        obtain ⟨p, hp, hi, he⟩ := State.around_some hx
        obtain ⟨hw, hd⟩ := hs.root hp
        obtain ⟨h1, h2, -, -, -, -, h7⟩ := around_spec p.2 hw hd (within_of_inside hc.1 hi) he
        have hba : b.Inside a := ⟨h2.1, h2.2.1⟩
        refine ⟨⟨hc.1, ⟨p.1, List.mem_map_of_mem hp, hi⟩, fun l hl => ?_⟩, hc.2⟩
        obtain ⟨q, hq, hl⟩ := mem_live.mp hl
        by_cases hqp : p = q
        · subst hqp
          rcases h7 l hl with h | h
          · rw [(isFree_iff v _ _).mp hf] at h; cases h
          · exact h.mono hba
        · have hl' := live_within q.2 (hs.root hq).1 (hs.root hq).2 l hl
          exact (disjoint_of_roots hs hp hq hi ⟨hl'.1, hl'.2.1⟩).resolve_left hqp
    · cases h
  · rintro ⟨⟨h1, ⟨r, hr, hi⟩, h3⟩, hm⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hw, hd⟩ := hs.root hp
    have hx := State.around_eq hs hp hi
    rcases hv : p.2.around b p.1.offset p.1.order with ⟨a, v⟩
    rw [hv] at hx
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := around_spec p.2 hw hd (within_of_inside h1 hi) hv
    have clear : ∀ x ∈ v.liveBlocks a.offset a.order, b.Disjoint x :=
      fun x hx => h3 x (mem_live.mpr ⟨p, hp, g5 x hx⟩)
    have hs0 := b.size_pos
    unfold stepAt
    rw [ite_eq_left ⟨h1, hm⟩, hx]
    cases v with
    | free => exact ⟨_, rfl⟩
    | live =>
      have := clear a (by simp [liveBlocks])
      simp only [Within, Block.Disjoint, Block.stop, Block.size] at *; omega
    | node l u =>
      have hf : (node l u).isFree = true := by
        rw [isFree_iff _ a.offset a.order, List.eq_nil_iff_forall_not_mem]
        intro x hx
        have h4 := clear x hx
        have h5 := live_within _ g3 g1.2.2.1 x hx
        have h6 : a.order = b.order := by simpa using g4
        have := x.size_pos
        simp only [Within, h6] at g2 h5
        simp only [Within, Block.Disjoint, Block.stop, Block.size] at *; omega
      obtain ⟨q, _, h, -⟩ := firstMerge_progress _ g3 g1.2.2.1 hf (by simp [nodes])
      simp only [hf, h, ite_true]
      exact ⟨_, rfl⟩

/-! ## The cheapest block -/

/-- Going through a list with `fewer` finds the least, and it was in the list or the best
before. -/
theorem foldl_fewer (l : List (Block × Nat)) : ∀ (best : Option (Block × Nat)),
    (∀ x, l.foldl fewer best = some x → (best = some x ∨ x ∈ l) ∧
      (∀ y ∈ l, x.2 ≤ y.2) ∧ ∀ y, best = some y → x.2 ≤ y.2) ∧
    (l.foldl fewer best = none ↔ best = none ∧ l = []) := by
  induction l with
  | nil =>
    intro best
    refine ⟨fun x h => ?_, by simp⟩
    have h : best = some x := h
    exact ⟨.inl h, by simp, fun y hy => by rw [h] at hy; cases hy; exact Nat.le_refl _⟩
  | cons a l ih =>
    intro best
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (fewer best a)
    constructor
    · intro x hx
      obtain ⟨g1, g2, g3⟩ := h1 x hx
      cases best with
      | none =>
        have g3 := g3 a rfl
        refine ⟨.inr ?_, ?_, fun y hy => by cases hy⟩
        · rcases g1 with g1 | g1
          · cases g1; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ g1
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact g3
          · exact g2 y hy
      | some z =>
        simp only [fewer] at g1 g3
        split at g1 <;> rename_i hlt <;> simp only [hlt, ite_true, ite_false] at g3 <;>
          have g3 := g3 _ rfl
        · refine ⟨?_, ?_, fun y hy => by cases hy; omega⟩
          · rcases g1 with g1 | g1
            · cases g1; exact .inr (List.mem_cons_self ..)
            · exact .inr (List.mem_cons_of_mem _ g1)
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact g3
            · exact g2 y hy
        · refine ⟨?_, ?_, fun y hy => by cases hy; exact g3⟩
          · rcases g1 with g1 | g1
            · exact .inl g1
            · exact .inr (List.mem_cons_of_mem _ g1)
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · omega
            · exact g2 y hy
    · rw [h2]
      cases best with
      | none => simp [fewer]
      | some z => simp only [fewer]; split <;> simp

theorem mem_freeable {s : State} (hs : s.Invariant) {k n : Nat} {p : Block} :
    (p, n) ∈ s.freeable k ↔ p.order = k ∧ p.Aligned ∧
      ∃ v, s.around p = some (p, v) ∧ v.isFree ∧ v.nodes = n := by
  simp only [State.freeable, List.mem_flatMap]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨hw, hd⟩ := hs.root hq
    obtain ⟨h1, h2, v, h3, h4⟩ := (freeable_iff q.2 hw hd).mp h
    exact ⟨h1, Nat.mod_eq_zero_of_dvd h2.2.2.1, v,
      by rw [State.around_eq hs hq ⟨h2.1, h2.2.1⟩, h3], h4⟩
  · rintro ⟨h1, h2, v, h3, h4⟩
    obtain ⟨q, hq, hi, h5⟩ := State.around_some h3
    obtain ⟨hw, hd⟩ := hs.root hq
    exact ⟨q, hq, (freeable_iff q.2 hw hd).mpr ⟨h1, within_of_inside h2 hi, v, h5, h4⟩⟩

/-- Inside a free block nothing needs a merge. -/
theorem around_free_block {s : State} (hs : s.Invariant) {f b : Block} (hf : f ∈ s.free)
    (hb : b.Aligned) (hi : b.Inside f) : s.around b = some (f, free) := by
  obtain ⟨p, hp, hf⟩ := mem_free.mp hf
  obtain ⟨hw, hd⟩ := hs.root hp
  have h1 := free_within p.2 hw hd f hf
  have h2 : b.Inside p.1 := hi.trans ⟨h1.1, h1.2.1⟩
  rw [State.around_eq hs hp h2, around_of_free p.2 hw hd (within_of_inside hb h2) hf
    (within_of_inside hb hi)]

/-- The first part of a free block. -/
theorem first_part {s : State} (hs : s.Invariant) {f : Block} (hf : f ∈ s.free) {k : Nat}
    (hk : k ≤ f.order) : (⟨f.offset, k⟩ : Block).Aligned ∧ (⟨f.offset, k⟩ : Block).Inside f := by
  have h := (free_geometry hs hf).1
  refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hk)
    (Nat.dvd_of_mod_eq_zero h)), Nat.le_refl _, ?_⟩
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hk) _

/-- An available block of an order that no free block has is wholly free and divided. -/
theorem available_freeable {s : State} (hs : s.Invariant) {b : Block} (hb : s.Available b)
    (hm : s.minOrder ≤ b.order) (hn : bestFit b.order s.free = none) :
    (b, s.mergesAt b) ∈ s.freeable b.order := by
  obtain ⟨step, h⟩ := (stepAt_isOk_iff hs b).mpr ⟨hb, hm⟩
  rw [mem_freeable hs]
  refine ⟨rfl, hb.1, ?_⟩
  unfold stepAt at h
  rw [ite_eq_left ⟨hb.1, hm⟩] at h
  cases hx : s.around b with
  | none => rw [hx] at h; cases h
  | some x =>
    obtain ⟨a, v⟩ := x
    obtain ⟨p, hp, hi, he⟩ := State.around_some hx
    obtain ⟨hw, hd⟩ := hs.root hp
    obtain ⟨g1, g2, g3, g4, -, g6, -⟩ := around_spec p.2 hw hd (within_of_inside hb.1 hi) he
    have hf : v ≠ free := by
      rintro rfl
      exact bestFit_none.mp hn a (mem_free.mpr ⟨p, hp, g6 a (by simp [freeBlocks])⟩) g2.2.2.2.2
    have h : (if v.isFree then match v.firstMerge a.offset a.order with
        | some p => .ok (.merge p)
        | none => .error .notFree else .error .notFree : Except Refusal Step) = .ok step := by
      rw [hx] at h
      cases v with
      | free => exact absurd rfl hf
      | live => exact h
      | node l u => exact h
    split at h
    case isFalse => cases h
    rename_i hv
    have ho : a.order = b.order := by
      rcases g4 with h | h | h
      · exact h
      · exact absurd h hf
      · subst h; simp [isFree] at hv
    have hab : a = b := by
      unfold Within at g2
      cases a; cases b; simp only at *; subst ho; congr; omega
    subst hab
    exact ⟨v, rfl, hv, by simp [State.mergesAt, hx]⟩

/-- `cheapest` names a block of the order asked for that can be made free, and says how many
merges it takes. No other block of that order takes fewer. It refuses when `plan` does. -/
theorem cheapest_spec {s : State} (hs : s.Invariant) (k : Nat) :
    match cheapest s k with
    | .ok (b, n) => s.minOrder ≤ k ∧ b.order = k ∧ s.Available b ∧ s.mergesAt b = n ∧
        ∀ c : Block, c.order = k → s.Available c → n ≤ s.mergesAt c
    | .error r => plan s k = .error r := by
  unfold cheapest
  by_cases hk : k < s.minOrder
  · simp only [hk, ite_true]; unfold plan; simp [hk]
  simp only [hk, ite_false]
  cases hb : bestFit k s.free with
  | some f =>
    obtain ⟨h1, h2, -⟩ := bestFit_some hb
    obtain ⟨h3, h4⟩ := first_part hs h1 h2
    have hx := around_free_block hs h1 h3 h4
    refine ⟨by omega, rfl, ((stepAt_isOk_iff hs _).mp ?_).1, by simp [State.mergesAt, hx, nodes],
      fun _ _ _ => Nat.zero_le _⟩
    unfold stepAt
    rw [ite_eq_left ⟨h3, by simp only; omega⟩, hx]; exact ⟨_, rfl⟩
  | none =>
    obtain ⟨h1, h2⟩ := foldl_fewer (s.freeable k) none
    dsimp only
    cases hx : (s.freeable k).foldl fewer none with
    | none =>
      have hnil := (h2.mp hx).2
      refine (plan_refuses_iff hs k _).mpr (.inr ⟨by omega, ?_, rfl⟩)
      rintro ⟨b, rfl, hb'⟩
      have := available_freeable hs hb' (by omega) hb
      rw [hnil] at this; cases this
    | some x =>
      obtain ⟨b, n⟩ := x
      obtain ⟨g1, g2, -⟩ := h1 _ hx
      have g1 := g1.resolve_left (by simp)
      obtain ⟨g3, g4, v, g5, g6, g7⟩ := (mem_freeable hs).mp g1
      have hm : s.mergesAt b = n := by simp [State.mergesAt, g5, g7]
      refine ⟨by omega, g3, ((stepAt_isOk_iff hs b).mp ?_).1, hm, fun c hc hav => ?_⟩
      · have hv : v ≠ free := by
          rintro rfl
          obtain ⟨p, hp, hi, he⟩ := State.around_some g5
          obtain ⟨hw, hd⟩ := hs.root hp
          have := (around_spec p.2 hw hd (within_of_inside g4 hi) he).2.2.2.2.2.1 b
            (by simp [freeBlocks])
          exact bestFit_none.mp hb b (mem_free.mpr ⟨p, hp, this⟩) (by omega)
        obtain ⟨p, hp, hi, he⟩ := State.around_some g5
        obtain ⟨hw, hd⟩ := hs.root hp
        obtain ⟨-, i2, i3, -⟩ := around_spec p.2 hw hd (within_of_inside g4 hi) he
        obtain ⟨q, -, i4, -⟩ := firstMerge_progress v i3 i2.2.2.1 g6 (nodes_pos g6 hv)
        unfold stepAt
        rw [ite_eq_left ⟨g4, by omega⟩, g5]
        cases v with
        | free => exact absurd rfl hv
        | live => simp [isFree] at g6
        | node l u => simp only [g6, i4, ite_true]; exact ⟨_, rfl⟩
      · subst hc
        exact g2 _ (available_freeable hs hav (by omega) hb)

/-- It refuses exactly when `plan` refuses, for the same reason. -/
theorem cheapest_refuses_iff {s : State} (hs : s.Invariant) (k : Nat) (r : Refusal) :
    cheapest s k = .error r ↔ plan s k = .error r := by
  have h := cheapest_spec hs k
  constructor
  · intro e; rw [e] at h; exact h
  · intro e
    cases hc : cheapest s k with
    | error r' => rw [hc] at h; rw [h] at e; cases e; rfl
    | ok x =>
      obtain ⟨b, n⟩ := x
      rw [hc] at h
      rcases (plan_refuses_iff hs k r).mp e with ⟨h1, -⟩ | ⟨-, h1, -⟩
      · omega
      · exact absurd ⟨b, h.2.1, h.2.2.1⟩ h1

end Cada.BlockTree

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree State fewer)

/-! ## Counting inside one block -/

/-- What `countIn` still has to count, if it began at node `i`. -/
abbrev CountLeft (m : Mem) (a t i : Nat) (j k n : Nat) : Prop :=
  ∃ y, RestFrom i m a t 0 0 (fun _ _ s => s.nodes) (· + ·) 0 j k y n

theorem countIn_spec {m : Mem} {i : Nat} (a l t lim : UInt64) (h : Room m a.toNat l.toNat)
    (ht : t.toNat ≤ l.toNat) (j k acc : UInt64) (up : Bool)
    (hj : InTree j.toNat k.toNat l.toNat) (hlim : lim.toNat < 2 ^ 32) : ∀ {n : Nat},
    CountLeft m a.toNat t.toNat i j.toNat k.toNat n → acc.toNat ≤ lim.toNat →
    (up = true →
      (countIn m a l t lim h ht j k acc up hj).toNat = min (acc.toNat + n) lim.toNat) ∧
    (up = false → ∀ s, Holds m a.toNat j.toNat k.toNat s →
      (countIn m a l t lim h ht j k acc up hj).toNat =
        min (acc.toNat + s.nodes + n) lim.toNat) := by
  induction j, k, acc, up, hj using countIn.induct (m := m) (a := a) (l := l) (t := t)
    (lim := lim) (h := h) (ht := ht) with
  | case1 j k acc hj hk hkl hu he ih =>
    intro n ⟨y, hr⟩ hb
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    obtain ⟨v, n', hv, hr', rfl⟩ := hr.across hk ((toNat_even j).mp he)
    have e := (hj.across hkl he).1
    rw [← e] at hv hr'
    rw [countIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_left he,
      (ih ⟨_, hr'⟩ hb).2 rfl v hv, Nat.add_assoc]
  | case2 j k acc hj hk hkl hu he ih =>
    intro n ⟨y, hr⟩ hb
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    obtain ⟨y', hr'⟩ := hr.up hk (fun e => he ((toNat_even j).mpr e))
    rw [← hu.1, ← hu.2.1] at hr'
    rw [countIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_right he]
    exact (ih ⟨_, hr'⟩ hb).1 rfl
  | case3 j k acc hj hk =>
    intro n ⟨y, hr⟩ hb
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    have := hr.done (Nat.le_of_not_lt hk)
    rw [countIn, dite_eq_left rfl, dite_eq_right hk, this]; omega
  | case4 j k acc up hj hup w hk hk' hlt ih =>
    intro n ⟨y, hr⟩ hb
    refine ⟨fun h' => absurd h' hup, fun _ s hm => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hw := hk.2
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl] at hw
    cases s with
    | free => simp [treeTag] at hw
    | live => simp [treeTag] at hw
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      have ek : k.toNat - 1 + 1 = k.toNat := by omega
      rw [← ek] at hr
      have hl' := hr.lower (k := k.toNat - 1) hv
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hl'
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hu
      have hlt' : (acc + 1).toNat < lim.toNat := hlt
      have e2 : (acc + 1).toNat = acc.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have := (ih ⟨_, hl'⟩ (Nat.le_of_lt hlt')).2 rfl u hu
      rw [countIn, dite_eq_right hup]
      refine (dite_eq_left hk).symm ▸ (ite_eq_left hlt).symm ▸ this.trans ?_
      simp only [Tree.nodes, e2]; omega
  | case5 j k acc up hj hup w hk hk' hlt =>
    intro n _ hb
    refine ⟨fun h' => absurd h' hup, fun _ s hm => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hw := hk.2
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl] at hw
    cases s with
    | free => simp [treeTag] at hw
    | live => simp [treeTag] at hw
    | node u v =>
      have e2 : (acc + 1).toNat = acc.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have hlt' : ¬ (acc + 1).toNat < lim.toNat := hlt
      rw [countIn, dite_eq_right hup]
      refine (dite_eq_left hk).symm ▸ (ite_eq_right hlt).symm ▸ ?_
      simp only [Tree.nodes]; omega
  | case6 j k acc up hj hup w hk ih =>
    intro n hr hb
    refine ⟨fun h' => absurd h' hup, fun _ s hm => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hz : s.nodes = 0 := by
      cases s with
      | free | live => rfl
      | node u v =>
        refine absurd ⟨show 0 < k.toNat from hm.2.1, ?_⟩ hk
        simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl]; rfl
    rw [hz, countIn, dite_eq_right hup]
    exact (dite_eq_right hk).symm ▸ (ih hr hb).1 rfl

/-! ## Over the wholly free blocks of one tree -/

/-- What `cheapIn` still has to look at. -/
abbrev CheapLeft (m : Mem) (a l mn x t : Nat) : Nat → Nat → Nat → List (Block × Nat) → Prop :=
  Rest m a l mn x (fun k y s => s.freeable (t + mn) y (k + mn)) (· ++ ·) []

/-- The count in the word is that of the least so far. -/
def Counts (w : UInt64) : Option (Block × Nat) → Prop
  | none => (packedHigh w).toNat = 2 ^ 32 - 1
  | some x => (packedHigh w).toNat = x.2 ∧ x.2 < 2 ^ 32 - 1

/-- The word names this block, in a root of level `l` at `x`, with its count. -/
def Names (l mn x t : Nat) (w : UInt64) (p : Block × Nat) : Prop :=
  Counts w (some p) ∧ 2 ^ (l - t) ≤ (packedLow w).toNat ∧
    (packedLow w).toNat < 2 ^ (l - t + 1) ∧ p.1.order = t + mn ∧
    p.1.offset + 2 ^ (l + mn) = x + (packedLow w).toNat * 2 ^ (t + mn)

/-- The word is the old one and nothing in the list is less, or it names the least. -/
def Better (l mn x t : Nat) (old w : UInt64) (acc : Option (Block × Nat))
    (found : List (Block × Nat)) : Prop :=
  (w = old ∧ found.foldl fewer acc = acc) ∨
    ∃ p, found.foldl fewer acc = some p ∧ Names l mn x t w p ∧
      (packedHigh w).toNat < (packedHigh old).toNat

/-- Nothing is less than one merge. -/
theorem fewer_one {l : List (Block × Nat)} {p : Block × Nat} (hp : p.2 ≤ 1)
    (h : ∀ q ∈ l, 1 ≤ q.2) : l.foldl fewer (some p) = some p := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have := h q (List.mem_cons_self ..)
    rw [List.foldl_cons, show fewer (some p) q = some p by
      simp only [fewer]; exact ite_eq_right (by omega)]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- One more block, with fewer merges than the least so far, or not. -/
theorem Counts.fewer {w : UInt64} {acc : Option (Block × Nat)} (h : Counts w acc)
    {p : Block × Nat} (hp : p.2 < 2 ^ 32 - 1) :
    fewer acc p = if p.2 < (packedHigh w).toNat then some p else acc := by
  cases acc with
  | none => simp only [Counts] at h; rw [h, ite_eq_left hp]; rfl
  | some q => simp only [Counts] at h; rw [h.1]; rfl

/-- A tree has no wholly free block of a level that its word does not show. -/
theorem freeable_none {mn t : Nat} (s : Tree) : ∀ {y k : Nat}, s.WellFormed 0 k →
    hasRegion k t s = false → s.freeable (t + mn) y (k + mn) = [] := by
  induction s with
  | free | live =>
    intro y k _ h
    unfold Tree.freeable
    by_cases hk : k = t
    · subst hk; simp [hasRegion, Tree.isFree] at h ⊢
    · rw [ite_eq_right (by omega)]
  | node u v hu hv =>
    intro y k hw h
    by_cases hk : k = t
    · subst hk
      rw [hasRegion_top hw] at h
      unfold Tree.freeable; simp [h]
    · have h0 := hw.1
      simp only [hasRegion, Bool.or_eq_false_iff] at h
      unfold Tree.freeable
      rw [ite_eq_right (by omega), show k + mn - 1 = k - 1 + mn by omega]
      simp only [hu hw.2.1 h.1.1, hv hw.2.2 h.1.2]; rfl

theorem nodes_small {k : Nat} {s : Tree} (hw : s.WellFormed 0 k) (hk : k ≤ 30) :
    s.nodes < 2 ^ 32 - 1 := by
  have := Tree.nodes_lt s hw
  have : 2 ^ (k - 0) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- What the walk does at a wholly free block of the level asked for. -/
theorem at_region {m : Mem} {mn x : Nat} (a l t : UInt64) (h : Room m a.toNat l.toNat)
    (ht : t.toNat ≤ l.toNat) (j k best : UInt64) (hj : InTree j.toNat k.toNat l.toNat)
    (htk : t.toNat ≤ k.toNat) {y : Nat} {n : List (Block × Nat)} {acc : Option (Block × Nat)}
    (hr : CheapLeft m a.toNat l.toNat mn x t.toNat j.toNat k.toNat y n) (hb : Counts best acc)
    {s : Tree} (hm : Holds m a.toNat j.toNat k.toNat s)
    (hg : test (m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)) (31 + t) = true)
    (hk : ¬ t < k) :
    let c := countIn m a l t (packedHigh best) h ht j k 0 false hj
    s.freeable (t.toNat + mn) y (k.toNat + mn) = [(⟨y, k.toNat + mn⟩, s.nodes)] ∧
      (c < packedHigh best → c.toNat = s.nodes) ∧
      (c < packedHigh best → Names l.toNat mn x t.toNat (pack j c) (⟨y, k.toNat + mn⟩, s.nodes) ∧
        (packedHigh (pack j c)).toNat < (packedHigh best).toNat) ∧
      (¬ c < packedHigh best → ¬ s.nodes < (packedHigh best).toNat) := by
  intro c
  have hl30 := h.level
  have hl : k.toNat ≤ 30 := by have := hj.1; omega
  have hkt : ¬ t.toNat < k.toNat := hk
  have etk : k.toNat = t.toNat := by omega
  have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
  have hlim : (packedHigh best).toNat < 2 ^ 32 := by
    cases acc with
    | none => simp only [Counts] at hb; omega
    | some q => simp only [Counts] at hb; omega
  have hn := nodes_small hm.fits hl
  have eq : (31 + t).toNat = 31 + t.toNat := by rw [UInt64.toNat_add]; simp; omega
  rw [test_eq (by omega), eq] at hg
  simp only [Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top] at hg
  rw [(bit_nodeWord s hl hm.fits t.toNat (by omega)).2, ← etk, hasRegion_top hm.fits] at hg
  have ec : c.toNat = min s.nodes (packedHigh best).toNat := by
    have := (countIn_spec (i := j.toNat) a l t (packedHigh best) h ht j k 0 false hj hlim
      ⟨0, by rw [etk]; exact .top⟩ (Nat.zero_le _)).2 rfl s hm
    simpa using this
  have hc : c < packedHigh best ↔ c.toNat < (packedHigh best).toNat := Iff.rfl
  rw [hc]
  refine ⟨by unfold Tree.freeable; rw [ite_eq_left (by omega), ite_eq_left hg],
    fun h => by omega, fun h => ?_, fun h => by omega⟩
  obtain ⟨p1, p2, -⟩ := pack_spec hp (k := c) (by omega)
  obtain ⟨q1, q2, q3⟩ := hr.place
  refine ⟨⟨⟨by rw [p1]; simp only; omega, hn⟩, by rw [p2, ← etk]; exact q3,
    by rw [p2, ← etk]; exact hj.2,
    by simp only; omega, by rw [p2, ← etk]; exact q2⟩, by rw [p1]; exact h⟩

theorem cheapIn_spec {m : Mem} {mn x : Nat} (a l t : UInt64) (h : Room m a.toNat l.toNat)
    (ht : t.toNat ≤ l.toNat) (j k best : UInt64) (up : Bool)
    (hj : InTree j.toNat k.toNat l.toNat) (htk : t.toNat ≤ k.toNat) :
    ∀ {y : Nat} {n : List (Block × Nat)} {acc : Option (Block × Nat)},
    CheapLeft m a.toNat l.toNat mn x t.toNat j.toNat k.toNat y n → Counts best acc →
    (∀ q ∈ n, 1 ≤ q.2) →
    (up = true →
      Better l.toNat mn x t.toNat best (cheapIn m a l t h ht j k best up hj) acc n) ∧
    (up = false → ∀ s, Holds m a.toNat j.toNat k.toNat s →
      (∀ q ∈ s.freeable (t.toNat + mn) y (k.toNat + mn), 1 ≤ q.2) →
      Better l.toNat mn x t.toNat best (cheapIn m a l t h ht j k best up hj) acc
        (s.freeable (t.toNat + mn) y (k.toNat + mn) ++ n)) := by
  have hl30 := h.level
  have eq : (31 + t).toNat = 31 + t.toNat := by rw [UInt64.toNat_add]; simp; omega
  induction j, k, best, up, hj using cheapIn.induct (m := m) (a := a) (l := l) (t := t)
    (h := h) (ht := ht) with
  | case1 j k best hj hk hu he ih =>
    intro y n acc hr hb hn
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    obtain ⟨v, n', hv, hr', rfl⟩ := hr.across hk ((toNat_even j).mp he)
    have e := (hj.across hk he).1
    rw [← e] at hv hr'
    rw [cheapIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_left he]
    exact (ih htk hr' hb fun q hq => hn q (List.mem_append_right _ hq)).2 rfl v hv
      fun q hq => hn q (List.mem_append_left _ hq)
  | case2 j k best hj hk hu he ih =>
    intro y n acc hr hb hn
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    obtain ⟨y', hr'⟩ := hr.up hk (fun e => he ((toNat_even j).mpr e))
    rw [← hu.1, ← hu.2.1] at hr'
    rw [cheapIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_right he]
    exact (ih (by rw [hu.1]; omega) hr' hb hn).1 rfl
  | case3 j k best hj hk =>
    intro y n acc hr hb hn
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    have := hr.done (Nat.le_of_not_lt hk)
    rw [cheapIn, dite_eq_left rfl, dite_eq_right hk, this]; exact .inl ⟨rfl, rfl⟩
  | case4 j k best up hj hup hg hk hk' ih =>
    intro y n acc hr hb hn
    refine ⟨fun h' => absurd h' hup, fun _ s hm hs => ?_⟩
    have hl : k.toNat ≤ 30 := by have := hj.1; omega
    have hkt : t.toNat < k.toNat := hk
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hg' := hg
    rw [test_eq (by omega), eq] at hg'
    simp only [Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top] at hg'
    rw [(bit_nodeWord s hl hm.fits t.toNat (by omega)).2] at hg'
    cases s with
    | free => simp [hasRegion] at hg'; omega
    | live => simp [hasRegion] at hg'
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      have ek : k.toNat - 1 + 1 = k.toNat := by omega
      rw [← ek] at hr
      have hl' := hr.lower (k := k.toNat - 1) hv
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hl'
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hu
      rw [cheapIn, dite_eq_right hup, dite_eq_left hg, dite_eq_left hk]
      have es : (Tree.node u v).freeable (t.toNat + mn) y (k.toNat + mn) =
          u.freeable (t.toNat + mn) y (k.toNat - 1 + mn) ++
            v.freeable (t.toNat + mn) (y + 2 ^ (k.toNat - 1 + mn)) (k.toNat - 1 + mn) := by
        rw [Tree.freeable, ite_eq_right (by omega),
          show k.toNat + mn - 1 = k.toNat - 1 + mn by omega]
      rw [es] at hs ⊢
      have := (ih (by rw [pred_toNat hk']; omega) hl' hb fun q hq => by
        rcases List.mem_append.mp hq with hq | hq
        · rw [pred_toNat hk'] at hq; exact hs q (List.mem_append_right _ hq)
        · exact hn q hq).2 rfl u hu
      rw [pred_toNat hk'] at this
      rw [List.append_assoc]
      exact this fun q hq => hs q (List.mem_append_left _ hq)
  | case5 j k best up hj hup hg hk c hc h1 =>
    intro y n acc hr hb hn
    refine ⟨fun h' => absurd h' hup, fun _ s hm hs => ?_⟩
    have hl : k.toNat ≤ 30 := by have := hj.1; omega
    obtain ⟨e1, e2, e3, e4⟩ := at_region a l t h ht j k best hj htk hr hb hm hg hk
    have hc' : c.toNat = s.nodes := e2 hc
    have h1' : c.toNat ≤ 1 := h1
    have hlt : c.toNat < (packedHigh best).toNat := hc
    have hsm := nodes_small hm.fits hl
    rw [cheapIn, dite_eq_right hup, dite_eq_left hg, dite_eq_right hk]
    refine (ite_eq_left hc).symm ▸ (ite_eq_left h1).symm ▸ .inr ⟨_, ?_, e3 hc⟩
    rw [e1, List.singleton_append, List.foldl_cons, hb.fewer (by simp only; omega),
      ite_eq_left (by simp only; omega)]
    exact fewer_one (by simp only; omega) hn
  | case6 j k best up hj hup hg hk c hc h1 ih =>
    intro y n acc hr hb hn
    refine ⟨fun h' => absurd h' hup, fun _ s hm hs => ?_⟩
    have hl : k.toNat ≤ 30 := by have := hj.1; omega
    obtain ⟨e1, e2, e3, e4⟩ := at_region a l t h ht j k best hj htk hr hb hm hg hk
    have hc' : c.toNat = s.nodes := e2 hc
    have hlt : c.toNat < (packedHigh best).toNat := hc
    have hsm := nodes_small hm.fits hl
    obtain ⟨e5, e6⟩ := e3 hc
    rw [cheapIn, dite_eq_right hup, dite_eq_left hg, dite_eq_right hk]
    refine (ite_eq_left hc).symm ▸ (ite_eq_right h1).symm ▸ ?_
    rw [e1, List.singleton_append]
    have hf : fewer acc (⟨y, k.toNat + mn⟩, s.nodes) = some (⟨y, k.toNat + mn⟩, s.nodes) := by
      rw [hb.fewer (by simp only; omega), ite_eq_left (by simp only; omega)]
    unfold Better
    rw [List.foldl_cons, hf]
    rcases (ih htk hr e5.1 hn).1 rfl with ⟨g1, g2⟩ | ⟨p, g1, g2, g3⟩
    · exact .inr ⟨_, g2, by rw [g1]; exact e5, by rw [g1]; exact e6⟩
    · exact .inr ⟨p, g1, g2, Nat.lt_trans g3 e6⟩
  | case7 j k best up hj hup hg hk c hc ih =>
    intro y n acc hr hb hn
    refine ⟨fun h' => absurd h' hup, fun _ s hm hs => ?_⟩
    have hl : k.toNat ≤ 30 := by have := hj.1; omega
    obtain ⟨e1, e2, e3, e4⟩ := at_region a l t h ht j k best hj htk hr hb hm hg hk
    have hlt : ¬ s.nodes < (packedHigh best).toNat := e4 hc
    rw [cheapIn, dite_eq_right hup, dite_eq_left hg, dite_eq_right hk]
    refine (ite_eq_right hc).symm ▸ ?_
    unfold Better
    rw [e1, List.singleton_append, List.foldl_cons, hb.fewer (nodes_small hm.fits hl),
      ite_eq_right hlt]
    exact (ih htk hr hb hn).1 rfl
  | case8 j k best up hj hup hg ih =>
    intro y n acc hr hb hn
    refine ⟨fun h' => absurd h' hup, fun _ s hm _ => ?_⟩
    have hl : k.toNat ≤ 30 := by have := hj.1; omega
    have hg' := hg
    rw [test_eq (by omega), eq] at hg'
    simp only [Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, Bool.not_eq_true] at hg'
    rw [(bit_nodeWord s hl hm.fits t.toNat (by omega)).2] at hg'
    rw [freeable_none s hm.fits hg', cheapIn, dite_eq_right hup, dite_eq_right hg]
    exact (ih htk hr hb hn).1 rfl

/-! ## Over the roots -/

/-- The wholly free blocks of level `t` in the roots from `r` on. -/
noncomputable def freeableFrom (m : Mem) (t r : Nat) : List (Block × Nat) :=
  (List.range' r (count m - r)).flatMap fun s =>
    (treeOf m s).freeable (t + minOf m) (offsetOf m s) (levelOf m s + minOf m)

theorem freeableFrom_step {m : Mem} {t r : Nat} (h : r < count m) : freeableFrom m t r =
    (treeOf m r).freeable (t + minOf m) (offsetOf m r) (levelOf m r + minOf m) ++
      freeableFrom m t (r + 1) := by
  unfold freeableFrom
  rw [show count m - r = count m - (r + 1) + 1 by omega, List.range'_succ, List.flatMap_cons]

/-- The word and the root name the least so far. -/
def Least (m : Mem) (t : Nat) (best br : UInt64) : Option (Block × Nat) → Prop
  | none => Counts best none ∧ ¬ br.toNat < count m
  | some p => br.toNat < count m ∧ t ≤ levelOf m br.toNat ∧
      Names (levelOf m br.toNat) (minOf m) (offsetOf m br.toNat) t best p

theorem Least.counts {m : Mem} {t : Nat} {best br : UInt64} {acc : Option (Block × Nat)}
    (h : Least m t best br acc) : Counts best acc := by
  cases acc with
  | none => exact h.1
  | some p => exact h.2.2.1

/-- The answer is the least of what was found, or that there is nothing. -/
theorem cheapFrom_spec {m : Mem} (h : Wf m) (t r best br : UInt64) :
    ∀ {acc : Option (Block × Nat)}, Least m t.toNat best br acc →
    (∀ q ∈ freeableFrom m t.toNat r.toNat, 1 ≤ q.2) →
    have hs : 4 ≤ m.size := by have := h.table; omega
    match (freeableFrom m t.toNat r.toNat).foldl fewer acc with
    | some (b, n) => ∃ c y o : UInt64, cheapFrom m h t r best br = answer m hs c y o ∧
        c.toNat = n ∧ b = ⟨y.toNat, o.toNat⟩
    | none => cheapFrom m h t r best br = status m hs 3 := by
  -- the answer once the search is over
  have over : ∀ (r best br : UInt64) (acc : Option (Block × Nat)), Least m t.toNat best br acc →
      ¬ (r < m.get 5 (by have := h.table; simp; omega) ∧ 1 < packedHigh best) →
      have hs : 4 ≤ m.size := by have := h.table; omega
      match acc with
      | some (b, n) => ∃ c y o : UInt64, cheapFrom m h t r best br = answer m hs c y o ∧
          c.toNat = n ∧ b = ⟨y.toNat, o.toNat⟩
      | none => cheapFrom m h t r best br = status m hs 3 := by
    intro r best br acc hl hr hs
    cases acc with
    | none =>
      have hb : ¬ br < m.get 5 (by have := h.table; simp; omega) := by
        simpa [count, UInt64.lt_iff_toNat_lt] using hl.2
      rw [cheapFrom, dite_eq_right hr, dite_eq_right hb]
    | some p =>
      obtain ⟨⟨bo, bk⟩, n⟩ := p
      obtain ⟨hb', htl, hc, h1, h2, h3, h4⟩ := hl
      have hb : br < m.get 5 (by have := h.table; simp; omega) := by
        simpa [count, UInt64.lt_iff_toNat_lt] using hb'
      have ha := h.row hb'
      refine ⟨_, _, _, by rw [cheapFrom, dite_eq_right hr, dite_eq_left hb], hc.1, ?_⟩
      have hlow := h.below hb'
      have e4 : (m.get 4 (by have := h.table; simp; omega)).toNat = minOf m := by
        rw [Mem.get_eq]; rfl
      have ex : (m.get (row br) (by omega)).toNat = offsetOf m br.toNat := by
        rw [Mem.get_eq, ha.1]; rfl
      have el : (m.get (row br + 1) (by omega)).toNat = levelOf m br.toNat := by
        rw [Mem.get_eq, ha.2.1]; rfl
      simp only at h3 h4
      have hbo : bo < 2 ^ 64 := by
        have g1 := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos (t.toNat + minOf m))
        rw [← Nat.pow_add, show levelOf m br.toNat - t.toNat + 1 + (t.toNat + minOf m) =
          levelOf m br.toNat + minOf m + 1 by omega, Nat.pow_succ] at g1
        omega
      obtain ⟨g3, g4⟩ := nodeOffset_eq (x := m.get (row br) (by omega))
        (l := m.get (row br + 1) (by omega)) (j := packedLow best) (k := t)
        (mn := m.get 4 (by have := h.table; simp; omega)) (y := bo)
        (by rw [el]; exact (h.room _ hb').level) (by rw [el, e4]; exact h.order _ hb')
        (by rw [el]; exact htl) (by rw [el]; exact h1) (by rw [el, e4, ex]; exact h4) hbo
      simp only [Block.mk.injEq]
      exact ⟨g3.symm, by rw [g4, e4]; exact h3⟩
  have few := h.few
  -- the search is over when there are no more roots, or nothing can be less
  have stop : ∀ (r best br : UInt64) (acc : Option (Block × Nat)), Least m t.toNat best br acc →
      ¬ (r < m.get 5 (by have := h.table; simp; omega) ∧ 1 < packedHigh best) →
      (∀ q ∈ freeableFrom m t.toNat r.toNat, 1 ≤ q.2) →
      (freeableFrom m t.toNat r.toNat).foldl fewer acc = acc := by
    intro r best br acc hl hr hn
    by_cases hr' : r.toNat < count m
    · have hb : ¬ 1 < (packedHigh best).toNat := fun hb =>
        hr ⟨by simpa [count, UInt64.lt_iff_toNat_lt] using hr', hb⟩
      have hc := hl.counts
      cases acc with
      | none => simp only [Counts] at hc; omega
      | some p => simp only [Counts] at hc; exact fewer_one (by omega) hn
    · unfold freeableFrom
      rw [show count m - r.toNat = 0 by omega]; rfl
  -- what one tree adds
  have one : ∀ (r best br : UInt64) (hr' : r.toNat < count m) (acc : Option (Block × Nat)),
      Least m t.toNat best br acc → (∀ q ∈ freeableFrom m t.toNat r.toNat, 1 ≤ q.2) →
      ∀ (w : UInt64) (ht : t ≤ m.get (row r + 1) (by have := h.row hr'; omega)),
      w = cheapIn m (m.get (row r + 2) (by have := h.row hr'; omega))
        (m.get (row r + 1) (by have := h.row hr'; omega)) t
        (by have ha := h.row hr'; simp only [Mem.get_eq, ha.2.1, ha.2.2.1]; exact h.room _ hr')
        ht 1 (m.get (row r + 1) (by have := h.row hr'; omega)) best false
        ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ →
      Better (levelOf m r.toNat) (minOf m) (offsetOf m r.toNat) t.toNat best w acc
        ((treeOf m r.toNat).freeable (t.toNat + minOf m) (offsetOf m r.toNat)
          (levelOf m r.toNat + minOf m)) := by
    rintro r best br hr' acc hl hn w ht rfl
    have ha := h.row hr'
    have el : (m.get (row r + 1) (by omega)).toNat = levelOf m r.toNat := by
      rw [Mem.get_eq, ha.2.1]; rfl
    have ea : (m.get (row r + 2) (by omega)).toNat = baseOf m r.toNat := by
      rw [Mem.get_eq, ha.2.2.1]; rfl
    have := (cheapIn_spec (mn := minOf m) (x := offsetOf m r.toNat)
      (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega)) t
      (by rw [el, ea]; exact h.room _ hr') ht 1 (m.get (row r + 1) (by omega)) best false
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ ht .top hl.counts (by simp)).2 rfl
      (treeOf m r.toNat) (by rw [el, ea]; exact h.holds _ hr') (by
        rw [el]; intro q hq
        exact hn q (by rw [freeableFrom_step hr']; exact List.mem_append_left _ hq))
    rw [List.append_nil] at this
    simp only [el] at this
    exact this
  have next : ∀ r : UInt64, r.toNat < count m → (r + 1).toNat = r.toNat + 1 := by
    intro r hr; rw [UInt64.toNat_add]; simp; omega
  induction r, best, br using cheapFrom.induct (m := m) (h := h) (t := t) with
  | case1 r best br hs' hr hr' ha hm ht w hw ih =>
    intro acc hl hn hs
    rw [freeableFrom_step hr', List.foldl_append]
    have hn' : ∀ q ∈ freeableFrom m t.toNat (r + 1).toNat, 1 ≤ q.2 := by
      rw [next r hr']
      exact fun q hq => hn q (by rw [freeableFrom_step hr']; exact List.mem_append_right _ hq)
    have e : cheapFrom m h t r best br = cheapFrom m h t (r + 1) best br := by
      rw [cheapFrom, dite_eq_left hr, dite_eq_left ht]; exact ite_eq_left hw
    rcases one r best br hr' acc hl hn w ht rfl with ⟨-, g⟩ | ⟨p, -, -, g⟩
    · rw [g, e, ← next r hr']; exact ih hl hn'
    · rw [hw] at g; omega
  | case2 r best br hs' hr hr' ha hm ht w hw ih =>
    intro acc hl hn hs
    rw [freeableFrom_step hr', List.foldl_append]
    have hn' : ∀ q ∈ freeableFrom m t.toNat (r + 1).toNat, 1 ≤ q.2 := by
      rw [next r hr']
      exact fun q hq => hn q (by rw [freeableFrom_step hr']; exact List.mem_append_right _ hq)
    have e : cheapFrom m h t r best br = cheapFrom m h t (r + 1) w r := by
      rw [cheapFrom, dite_eq_left hr, dite_eq_left ht]; exact ite_eq_right hw
    rcases one r best br hr' acc hl hn w ht rfl with ⟨g, -⟩ | ⟨p, g1, g2, -⟩
    · exact absurd g hw
    · rw [g1, e, ← next r hr']
      have ht' : t.toNat ≤ levelOf m r.toNat := by
        have : t.toNat ≤ (m.get (row r + 1) (by omega)).toNat := ht
        rw [Mem.get_eq, ha.2.1] at this; exact this
      exact ih (acc := some p) ⟨hr', ht', g2⟩ hn'
  | case3 r best br hs' hr hr' ha hm ht ih =>
    intro acc hl hn hs
    rw [freeableFrom_step hr', List.foldl_append]
    have hn' : ∀ q ∈ freeableFrom m t.toNat (r + 1).toNat, 1 ≤ q.2 := by
      rw [next r hr']
      exact fun q hq => hn q (by rw [freeableFrom_step hr']; exact List.mem_append_right _ hq)
    have e : cheapFrom m h t r best br = cheapFrom m h t (r + 1) best br := by
      rw [cheapFrom, dite_eq_left hr]; exact dite_eq_right ht
    have ht' : ¬ t.toNat ≤ levelOf m r.toNat := by
      have : ¬ t.toNat ≤ (m.get (row r + 1) (by omega)).toNat := ht
      rw [Mem.get_eq, ha.2.1] at this; exact this
    rw [freeable_none _ (h.holds _ hr').fits (by
      rw [Bool.eq_false_iff]; intro hg; exact ht' (hasRegion_le _ hg)), e, ← next r hr']
    exact ih hl hn'
  | case4 r best br hs' hr hb hb' ha =>
    intro acc hl hn hs
    rw [stop r best br acc hl hr hn]; exact over r best br acc hl hr
  | case5 r best br hs' hr hb =>
    intro acc hl hn hs
    rw [stop r best br acc hl hr hn]; exact over r best br acc hl hr

end Cada.Core.BlockTree

/-!
# The cheapest block: the core does what its specification says

`cheapest_eq`, `stepAt_eq` and `planCheapest_eq` say that the three calls answer what
`Cada.BlockTree.cheapest`, `stepAt` and `planCheapest` do, on every argument, and leave the
tree as it was.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree Step State Refusal bestFit fewer)

/-- What `cheapest` answered: a block and a number of merges. -/
noncomputable def BlockTree.cheapestReply (p : BlockTree) : Except Refusal (Block × Nat) :=
  if (p.mem.read 0).toNat = 0 then
    .ok (⟨(p.mem.read 2).toNat, (p.mem.read 3).toNat⟩, (p.mem.read 1).toNat)
  else .error (refusalOf (p.mem.read 0).toNat)

/-- What `stepAt` answered. -/
noncomputable def BlockTree.stepReply (p : BlockTree) : Except Refusal Step :=
  if (p.mem.read 0).toNat = 0 then
    .ok (stepOf (p.mem.read 1) ⟨(p.mem.read 2).toNat, (p.mem.read 3).toNat⟩)
  else .error (refusalOf (p.mem.read 0).toNat)

theorem read_answer {m : Mem} (h : 4 ≤ m.size) (kind off ord : UInt64) :
    (answer m h kind off ord).read 0 = 0 ∧ (answer m h kind off ord).read 1 = kind ∧
      (answer m h kind off ord).read 2 = off ∧ (answer m h kind off ord).read 3 = ord := by
  simp [answer, Mem.read_set]

theorem freeable_eq (p : BlockTree) (t : Nat) :
    p.state.freeable (t + minOf p.mem) = freeableFrom p.mem t 0 := by
  unfold freeableFrom
  rw [Nat.sub_zero, ← List.range_eq_range']
  simp only [State.freeable, BlockTree.state, stateOf, List.flatMap_map]
  rfl

/-- `cheapest` names the block that the specification names, with the same number of merges,
or refuses as it does. -/
theorem cheapest_eq (p : BlockTree) (o : UInt64) : (cheapest p o).state = p.state ∧
    Cada.BlockTree.cheapest p.state o.toNat = (cheapest p o).cheapestReply := by
  obtain ⟨es, hp⟩ := plan_cases p o
  have hi : p.state.Invariant := p.wf.invariant
  unfold cheapest
  simp only [Mem.get_eq, UInt64.reduceToNat]
  rcases hp with ⟨h0, hp⟩ | ⟨h0, hp⟩
  · rw [ite_eq_left h0]
    refine ⟨((plan p o).wf.quiet (cheapMem_quiet _ o)).2.trans es, ?_⟩
    have hmin : p.state.minOrder ≤ o.toNat := Cada.BlockTree.plan_ok_min hi hp
    have hs : 4 ≤ (plan p o).mem.size := by have := (plan p o).wf.table; omega
    have hk : ¬ o.toNat < p.state.minOrder := by omega
    have hup := hp
    unfold Cada.BlockTree.plan at hup
    rw [ite_eq_right hk] at hup
    unfold Cada.BlockTree.cheapest BlockTree.cheapestReply cheapMem
    rw [ite_eq_right hk]
    simp only [Mem.get_eq, UInt64.reduceToNat]
    generalize hq : plan p o = q at *
    cases hb : bestFit o.toNat p.state.free with
    | some b =>
      -- a free block is large enough
      rw [hb] at hup
      simp only [Except.ok.injEq] at hup
      have hkind : q.mem.read 1 < 2 ∧ b.offset = (q.mem.read 2).toNat := by
        unfold stepOf at hup
        by_cases k0 : q.mem.read 1 = 0
        · rw [ite_eq_left k0] at hup
          split at hup
          · cases hup; exact ⟨by rw [k0]; decide, rfl⟩
          · cases hup
        · rw [ite_eq_right k0] at hup
          by_cases k1 : q.mem.read 1 = 1
          · rw [ite_eq_left k1] at hup
            split at hup
            · cases hup
            · cases hup; exact ⟨by rw [k1]; decide, rfl⟩
          · rw [ite_eq_right k1] at hup
            split at hup <;> split at hup <;> cases hup
      rw [ite_eq_left hkind.1]
      obtain ⟨r0, r1, r2, r3⟩ := read_answer hs 0 (q.mem.read 2) o
      simp only [r0, r1, r2, r3, hkind.2, UInt64.toNat_zero, ite_true]
    | none =>
      rw [hb] at hup
      have hkind : ¬ q.mem.read 1 < 2 := by
        intro hlt
        have hlt : (q.mem.read 1).toNat < 2 := hlt
        cases hr : (p.state.region o.toNat).bind
            fun (r, t) => t.firstMerge r.offset r.order with
        | none => simp only [hr] at hup; cases hup
        | some b =>
          simp only [hr, Except.ok.injEq] at hup
          unfold stepOf at hup
          rcases (by omega : (q.mem.read 1).toNat = 0 ∨ (q.mem.read 1).toNat = 1) with e | e
          · rw [ite_eq_left (UInt64.toNat_inj.mp e)] at hup; cases hup
          · have e : q.mem.read 1 = 1 := UInt64.toNat_inj.mp e
            rw [e, ite_eq_right (by decide), ite_eq_left rfl] at hup; cases hup
      rw [ite_eq_right hkind]
      have em : minOf q.mem = p.state.minOrder := congrArg State.minOrder es
      have e4 : (q.mem.read 4).toNat = minOf q.mem := rfl
      have et : (o - q.mem.read 4).toNat = o.toNat - minOf q.mem := toNat_sub (by
        rw [UInt64.le_iff_toNat_le, e4, em]; exact hmin)
      have ef : p.state.freeable o.toNat = freeableFrom q.mem (o - q.mem.read 4).toNat 0 := by
        rw [← freeable_eq, et, es]; congr 1; omega
      have hsp := cheapFrom_spec q.wf (o - q.mem.read 4) 0 0xffffffffffffffff (q.mem.read 5)
        (acc := none) ⟨by unfold Counts; decide, Nat.lt_irrefl _⟩ (by
          intro x hx
          rw [UInt64.toNat_zero, ← ef] at hx
          obtain ⟨b, n⟩ := x
          obtain ⟨g1, g2, v, g3, g4, g5⟩ := (Cada.BlockTree.mem_freeable hi).mp hx
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h
            have hv : v = .free := by
              cases v with
              | free => rfl
              | live => simp [Tree.isFree] at g4
              | node l u => simp [Tree.nodes] at g5
            subst hv
            obtain ⟨w, hw, hin, he⟩ := State.around_some g3
            obtain ⟨hwf, hd⟩ := hi.root hw
            have := (Tree.around_spec w.2 hwf hd (Cada.BlockTree.within_of_inside g2 hin) he).2.2.2.2.2.1
              b (by simp [Tree.freeBlocks])
            exact absurd (Nat.le_of_eq g1.symm) (Cada.BlockTree.bestFit_none.mp hb b
              (Cada.BlockTree.mem_free.mpr ⟨w, hw, this⟩))
          · exact h)
      simp only [UInt64.toNat_zero, ← ef] at hsp
      cases hf : (p.state.freeable o.toNat).foldl fewer none with
      | none =>
        rw [hf] at hsp
        simp only [hsp, read_status]; rfl
      | some x =>
        obtain ⟨b, n⟩ := x
        rw [hf] at hsp
        obtain ⟨c, y, k, g1, rfl, rfl⟩ := hsp
        obtain ⟨r0, r1, r2, r3⟩ := read_answer hs c y k
        simp only [g1, r0, r1, r2, r3, UInt64.toNat_zero, ite_true]
  · rw [ite_eq_right h0]
    refine ⟨es, ?_⟩
    rw [(Cada.BlockTree.cheapest_refuses_iff hi o.toNat _).mpr hp, BlockTree.cheapestReply,
      ite_eq_right (c := ((plan p o).mem.read 0).toNat = 0)
        fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))]

/-- `stepAt` answers with the step that the specification does, or refuses as it does. -/
theorem stepAt_eq (p : BlockTree) (off ord : UInt64) : (stepAt p off ord).state = p.state ∧
    Cada.BlockTree.stepAt p.state ⟨off.toNat, ord.toNat⟩ = (stepAt p off ord).stepReply := by
  have h := p.wf
  have hi : p.state.Invariant := h.invariant
  have hs : 4 ≤ p.mem.size := by have := h.table; omega
  have refused : ∀ q : BlockTree, q.mem.read 0 = 4 → q.stepReply = .error .notFree := by
    intro q e; unfold BlockTree.stepReply; rw [e]; rfl
  -- a step towards the block needs a root around it
  have inside : (∃ step, Cada.BlockTree.stepAt p.state ⟨off.toNat, ord.toNat⟩ = .ok step) →
      minOf p.mem ≤ ord.toNat ∧ (⟨off.toNat, ord.toNat⟩ : Block).Aligned ∧
        ∃ r < count p.mem, (⟨off.toNat, ord.toNat⟩ : Block).Inside (rootOf p.mem r) := by
    intro hst
    obtain ⟨⟨g1, ⟨r, hr, g2⟩, -⟩, g3⟩ := (Cada.BlockTree.stepAt_isOk_iff hi _).mp hst
    simp only [State.config, BlockTree.state, stateOf, List.map_map, List.mem_map,
      List.mem_range] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    exact ⟨g3, g1, r, hr, g2⟩
  have none_of : (∀ step, Cada.BlockTree.stepAt p.state ⟨off.toNat, ord.toNat⟩ ≠ .ok step) →
      Cada.BlockTree.stepAt p.state ⟨off.toNat, ord.toNat⟩ = .error .notFree := by
    intro hno
    cases he : Cada.BlockTree.stepAt p.state ⟨off.toNat, ord.toNat⟩ with
    | ok step => exact absurd he (hno step)
    | error r => rw [Cada.BlockTree.stepAt_error he]
  have holds_off : ∀ r, (⟨off.toNat, ord.toNat⟩ : Block).Inside (rootOf p.mem r) →
      Contains p.mem r off.toNat := by
    intro r ⟨h1, h2⟩
    have := Nat.two_pow_pos ord.toNat
    simp only [Block.stop, Block.size, rootOf] at h1 h2
    exact ⟨h1, by omega⟩
  unfold stepAt
  have hf := findRoot_spec h off 0 (by simp)
  simp only
  split
  next hr =>
    have hr' : (findRoot p.mem h off 0).toNat < count p.mem := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    refine ⟨(h.quiet (stepIn_quiet h _ hr' off ord (hf.2.1 hr'))).2, ?_⟩
    rcases stepIn_spec h _ hr' off ord (hf.2.1 hr') with ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩
    · rw [refused _ (by simp only [g2, read_status])]
      refine none_of fun step he => g1 ?_
      obtain ⟨i1, i2, s, hs', i3⟩ := inside ⟨step, he⟩
      obtain rfl := h.contains_unique hr' hs' (hf.2.1 hr') (holds_off s i3)
      exact ⟨i1, Cada.BlockTree.Block.Inside.order_le i3, i2⟩
    · have hx : p.state.around ⟨off.toNat, ord.toNat⟩ = some ((treeOf p.mem (findRoot p.mem h off 0).toNat).around
          ⟨off.toNat, ord.toNat⟩ (offsetOf p.mem (findRoot p.mem h off 0).toNat)
          (levelOf p.mem (findRoot p.mem h off 0).toNat + minOf p.mem)) :=
        State.around_eq hi (p := (rootOf p.mem (findRoot p.mem h off 0).toNat, treeOf p.mem (findRoot p.mem h off 0).toNat))
          (List.mem_map.mpr ⟨_, List.mem_range.mpr hr', rfl⟩) g3
      unfold Cada.BlockTree.stepAt BlockTree.stepReply
      rw [ite_eq_left ⟨g2, g1⟩, hx]
      generalize (treeOf p.mem (findRoot p.mem h off 0).toNat).around _ _ _ = x at g4
      obtain ⟨a, s⟩ := x
      rcases g4 with ⟨rfl, k, y, o, e, rfl, ek⟩ | ⟨i1, i2, y, o, e, i3⟩ | ⟨i1, e⟩
      · obtain ⟨r0, r1, r2, r3⟩ := read_answer hs k y o
        simp only [e, r0, r1, r2, r3, UInt64.toNat_zero, ite_true]
        rw [ek]
        split <;> rfl
      · obtain ⟨r0, r1, r2, r3⟩ := read_answer hs 2 y o
        simp only [e, r0, r1, r2, r3, UInt64.toNat_zero, ite_true]
        cases s with
        | free => exact absurd rfl i1
        | live => simp [Tree.isFree] at i2
        | node l u => simp only [i2, i3, ite_true]; rfl
      · simp only [e, read_status]
        cases s with
        | free => simp [Tree.isFree] at i1
        | live => rfl
        | node l u => simp only [i1]; rfl
  next hr =>
    have hr' : ¬ (findRoot p.mem h off 0).toNat < count p.mem := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    refine ⟨(h.quiet (status_quiet hs 4)).2, ?_⟩
    rw [refused _ (read_status hs 4)]
    refine none_of fun step he => ?_
    obtain ⟨-, -, s, hs', i3⟩ := inside ⟨step, he⟩
    exact hf.2.2 (Nat.le_of_not_lt hr') s (by simp) hs' (holds_off s i3)

/-- `planCheapest` answers with the step that the specification does, or refuses as it does. -/
theorem planCheapest_eq (p : BlockTree) (o : UInt64) : (planCheapest p o).state = p.state ∧
    Cada.BlockTree.planCheapest p.state o.toNat = (planCheapest p o).stepReply := by
  obtain ⟨h1, h2⟩ := cheapest_eq p o
  unfold planCheapest Cada.BlockTree.planCheapest
  rw [h2]
  simp only [Mem.get_eq, UInt64.reduceToNat]
  unfold BlockTree.cheapestReply
  by_cases h0 : (cheapest p o).mem.read 0 = 0
  · obtain ⟨h3, h4⟩ := stepAt_eq (cheapest p o) ((cheapest p o).mem.read 2) ((cheapest p o).mem.read 3)
    rw [ite_eq_left h0, ite_eq_left (by rw [h0]; rfl)]
    exact ⟨h3.trans h1, by rw [← h1]; exact h4⟩
  · have h0' : ¬ ((cheapest p o).mem.read 0).toNat = 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    rw [ite_eq_right h0, ite_eq_right h0']
    exact ⟨h1, by rw [BlockTree.stepReply, ite_eq_right h0']⟩

end Cada.Core.BlockTree
