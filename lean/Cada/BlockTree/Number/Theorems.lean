-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Number.Spec
import Cada.BlockTree.Theorems

/-!
# A number for every block

`number_inj`: different blocks have different numbers, whether or not they are in one tree.
`number_lt` and `number_onto`: the numbers are those below `Config.numbers`, each of them the
number of some block, so a table of that length is exactly enough. `number_halves`: the halves
of a block are next to each other. `State.numbers_nodup` says it for the blocks of a tree.
-/

namespace Cada.BlockTree

/-- The most blocks of a root. -/
theorem numbers_cons (m : Nat) (r : Block) (rest : List Block) :
    (⟨m, r :: rest⟩ : Config).numbers = 2 ^ (r.order - m + 1) - 1 + (⟨m, rest⟩ : Config).numbers := by
  have := Nat.two_pow_pos (r.order - m)
  simp only [Config.numbers, Config.maxNodes, List.map_cons, List.sum_cons, List.length_cons,
    Nat.pow_succ]
  omega

/-- What the number of a block inside root `r` is made of. -/
theorem number_parts {m : Nat} {r b : Block} (hm : m ≤ b.order) (hi : b.Inside r) :
    ∃ d q, d = r.order - b.order ∧ q = (b.offset - r.offset) / 2 ^ b.order ∧ q < 2 ^ d ∧
      2 ^ d ≤ 2 ^ (r.order - m) := by
  refine ⟨_, _, rfl, rfl, ?_, Nat.pow_le_pow_right (by decide) (by omega)⟩
  refine Nat.div_lt_of_lt_mul ?_
  have := Block.Inside.order_le hi
  rw [← Nat.pow_add, show b.order + (r.order - b.order) = r.order by omega]
  have := Nat.two_pow_pos b.order
  simp only [Block.Inside, Block.stop, Block.size] at hi; omega

/-- The number of a block that can be in a tree is below `Config.numbers`. -/
theorem number_lt {c : Config} {b : Block} (hb : c.Places b) : c.number b < c.numbers := by
  obtain ⟨m, rs⟩ := c
  obtain ⟨-, hm, hr⟩ := hb
  simp only at hm hr
  unfold Config.number
  simp only
  induction rs with
  | nil => obtain ⟨_, h, _⟩ := hr; cases h
  | cons r rest ih =>
    rw [numbers_cons]
    unfold numberFrom
    split
    next hi =>
      obtain ⟨d, q, rfl, rfl, h1, h2⟩ := number_parts hm hi
      rw [Nat.pow_succ]; omega
    next hi =>
      obtain ⟨r', h, hi'⟩ := hr
      have := ih ⟨r', (List.mem_cons.mp h).resolve_left (by rintro rfl; exact hi hi'), hi'⟩
      omega

/-- An aligned block inside an aligned root starts at a whole number of its sizes. -/
theorem offset_eq {r b : Block} (ha : r.Aligned) (hb : b.Aligned) (hi : b.Inside r) :
    b.offset = r.offset + (b.offset - r.offset) / 2 ^ b.order * 2 ^ b.order := by
  have h1 : 2 ^ b.order ∣ r.offset :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (Block.Inside.order_le hi)) (Nat.dvd_of_mod_eq_zero ha)
  rw [Nat.div_mul_cancel (Nat.dvd_sub (show 2 ^ b.order ∣ b.offset from Nat.dvd_of_mod_eq_zero hb) h1)]
  have := hi.1
  omega

/-- Different blocks have different numbers. -/
theorem number_inj {c : Config} (hc : c.Valid) {a b : Block} (ha : c.Places a) (hb : c.Places b)
    (h : c.number a = c.number b) : a = b := by
  obtain ⟨m, rs⟩ := c
  obtain ⟨ha, hma, hra⟩ := ha
  obtain ⟨hb, hmb, hrb⟩ := hb
  have hal : ∀ r ∈ rs, r.Aligned := fun r hr => (hc.1 r hr).1
  unfold Config.number at h
  simp only at hma hra hmb hrb h
  clear hc
  induction rs with
  | nil => obtain ⟨_, h, _⟩ := hra; cases h
  | cons r rest ih =>
    unfold numberFrom at h
    have rest_of : ∀ {x : Block}, (∃ s ∈ r :: rest, x.Inside s) → ¬ x.Inside r →
        ∃ s ∈ rest, x.Inside s := fun ⟨s, h, hi⟩ hn =>
      ⟨s, (List.mem_cons.mp h).resolve_left (by rintro rfl; exact hn hi), hi⟩
    split at h <;> rename_i hia <;> split at h <;> rename_i hib
    · obtain ⟨d, q, e1, e2, h1, h2⟩ := number_parts hma hia
      obtain ⟨d', q', e1', e2', h1', h2'⟩ := number_parts hmb hib
      rw [← e1, ← e1', ← e2, ← e2'] at h
      have ed : d = d' := by
        rcases Nat.lt_trichotomy d d' with hd | hd | hd
        · have := Nat.pow_le_pow_right (n := 2) (by decide) hd
          rw [Nat.succ_eq_add_one, Nat.pow_succ] at this; omega
        · exact hd
        · have := Nat.pow_le_pow_right (n := 2) (by decide) hd
          rw [Nat.succ_eq_add_one, Nat.pow_succ] at this; omega
      have eq : q = q' := by subst ed; omega
      have h3 := Block.Inside.order_le hia
      have h4 := Block.Inside.order_le hib
      have eo : a.order = b.order := by omega
      have hr := hal r (List.mem_cons_self ..)
      have h5 := offset_eq hr ha hia
      have h6 := offset_eq hr hb hib
      rw [← e2, eq, eo] at h5
      rw [← e2'] at h6
      cases a; cases b; simp only at *; subst eo; congr; omega
    · obtain ⟨d, q, e1, e2, h1, h2⟩ := number_parts hma hia
      rw [← e1, ← e2, Nat.pow_succ] at h; omega
    · obtain ⟨d, q, e1, e2, h1, h2⟩ := number_parts hmb hib
      rw [← e1, ← e2, Nat.pow_succ] at h; omega
    · exact ih (by omega) (rest_of hra hia) (rest_of hrb hib)
        fun s hs => hal s (List.mem_cons_of_mem _ hs)

/-- Every number below `Config.numbers` is that of a block. -/
theorem number_onto {c : Config} (hc : c.Valid) {n : Nat} (hn : n < c.numbers) :
    ∃ b, c.Places b ∧ c.number b = n := by
  obtain ⟨m, rs⟩ := c
  obtain ⟨hc, hp⟩ := hc
  unfold Config.number
  dsimp only at hc hp ⊢
  induction rs generalizing n with
  | nil => simp [Config.numbers, Config.maxNodes] at hn
  | cons r rest ih =>
    rw [numbers_cons] at hn
    obtain ⟨hal, hmr, -⟩ := hc r (List.mem_cons_self ..)
    by_cases hlt : n < 2 ^ (r.order - m + 1) - 1
    · -- the level of the block, and its place there
      obtain ⟨d, h1, h2⟩ : ∃ d, 2 ^ d ≤ n + 1 ∧ n + 1 < 2 ^ (d + 1) :=
        ⟨(n + 1).log2, Nat.log2_self_le (by omega), Nat.lt_log2_self⟩
      have hd : d ≤ r.order - m := by
        refine Nat.le_of_not_lt fun h => ?_
        have := Nat.pow_le_pow_right (n := 2) (by decide) h
        rw [Nat.succ_eq_add_one] at this; omega
      rw [Nat.pow_succ] at h2
      have e : 2 ^ r.order = 2 ^ d * 2 ^ (r.order - d) := by rw [← Nat.pow_add]; congr 1; omega
      have h3 := Nat.mul_le_mul_right (2 ^ (r.order - d)) (show n + 1 - 2 ^ d + 1 ≤ 2 ^ d by omega)
      rw [Nat.succ_mul, ← e] at h3
      have hin : (⟨r.offset + (n + 1 - 2 ^ d) * 2 ^ (r.order - d), r.order - d⟩ : Block).Inside r :=
        ⟨Nat.le_add_right .., by simp only [Block.stop, Block.size]; omega⟩
      refine ⟨⟨r.offset + (n + 1 - 2 ^ d) * 2 ^ (r.order - d), r.order - d⟩,
        ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le ..))
          (Nat.dvd_of_mod_eq_zero hal)) (Nat.dvd_mul_left ..)), by simp only; omega,
          r, List.mem_cons_self .., hin⟩, ?_⟩
      unfold numberFrom
      rw [ite_eq_left hin]
      simp only [Nat.add_sub_cancel_left]
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _), show r.order - (r.order - d) = d by omega]
      omega
    · obtain ⟨b, ⟨g1, g2, s, g3, g4⟩, h2⟩ :=
        ih (n := n - (2 ^ (r.order - m + 1) - 1)) (by omega)
          (fun s hs => hc s (List.mem_cons_of_mem _ hs)) (List.pairwise_cons.mp hp).2
      refine ⟨b, ⟨g1, g2, s, List.mem_cons_of_mem _ g3, g4⟩, ?_⟩
      have hn : ¬ b.Inside r := by
        intro hi
        have h5 := (List.pairwise_cons.mp hp).1 s g3
        have := b.size_pos
        simp only [Block.Inside, Block.Before, Block.stop] at *; omega
      unfold numberFrom
      rw [ite_eq_right hn]; omega

/-- The halves of a block are next to each other, the lower one first. -/
theorem number_halves {c : Config} (hc : c.Valid) {b : Block} (hb : c.Places b)
    (hm : c.minOrder < b.order) : c.number b.upper = c.number b.lower + 1 := by
  obtain ⟨m, rs⟩ := c
  obtain ⟨hal, -, hr⟩ := hb
  have hpw := hc.2
  unfold Config.number
  simp only at hm hr hpw ⊢
  clear hc
  have hp := two_pow_pred (o := b.order) (by omega)
  have hp0 := Nat.two_pow_pos (b.order - 1)
  induction rs with
  | nil => obtain ⟨_, h, _⟩ := hr; cases h
  | cons r rest ih =>
    unfold numberFrom
    by_cases hi : b.Inside r
    · have hl : b.lower.Inside r := by
        simp only [Block.Inside, Block.stop, Block.size, Block.lower] at *; omega
      have hu : b.upper.Inside r := by
        simp only [Block.Inside, Block.stop, Block.size, Block.upper] at *; omega
      rw [ite_eq_left hl, ite_eq_left hu]
      have := hi.1
      simp only [Block.lower, Block.upper]
      rw [show b.offset + 2 ^ (b.order - 1) - r.offset = b.offset - r.offset + 2 ^ (b.order - 1)
        by omega, Nat.add_div_right _ hp0]
      omega
    · obtain ⟨s, h, hi'⟩ := hr
      have hs := (List.mem_cons.mp h).resolve_left (by rintro rfl; exact hi hi')
      have hb := (List.pairwise_cons.mp hpw).1 s hs
      have hl : ¬ b.lower.Inside r := by
        simp only [Block.Inside, Block.Before, Block.stop, Block.size, Block.lower] at *; omega
      have hu : ¬ b.upper.Inside r := by
        simp only [Block.Inside, Block.Before, Block.stop, Block.size, Block.upper] at *; omega
      rw [ite_eq_right hl, ite_eq_right hu, ih ⟨s, hs, hi'⟩ (List.pairwise_cons.mp hpw).2]
      omega

/-! ## The blocks of a tree -/

/-- Every block of a tree can be one. -/
theorem State.places {s : State} (hs : s.Invariant) {b : Block} (hb : b ∈ s.blocks) :
    s.config.Places b := by
  obtain ⟨h1, h2, h3⟩ := blocks_geometry hs hb
  exact ⟨h1, h3, h2⟩

/-- Different blocks of a tree have different numbers. -/
theorem State.numbers_nodup {s : State} (hs : s.Invariant) :
    (s.blocks.map s.config.number).Nodup := by
  refine List.pairwise_map.mpr ((blocks_nested hs).imp_of_mem fun {a b} ha hb h e => ?_)
  obtain rfl := number_inj hs.1 (State.places hs ha) (State.places hs hb) e
  have := a.size_pos
  rcases h with h | h
  · omega
  · unfold Block.Disjoint Block.stop at h; omega

/-- The numbers of a tree's blocks are below `2 * maxNodes` and the number of roots. -/
theorem State.number_lt {s : State} (hs : s.Invariant) {b : Block} (hb : b ∈ s.blocks) :
    s.config.number b < 2 * s.config.maxNodes + s.roots.length := by
  have := Cada.BlockTree.number_lt (State.places hs hb)
  simpa [Config.numbers, State.config] using this

/-- The halves of a divided block of a tree, or of one that is about to be divided, are next to
each other, the lower one first. -/
theorem State.number_halves {s : State} (hs : s.Invariant) {b : Block} (hb : b ∈ s.blocks)
    (hm : s.minOrder < b.order) : s.config.number b.upper = s.config.number b.lower + 1 :=
  Cada.BlockTree.number_halves hs.1 (State.places hs hb) hm

/-- No step changes the number of a block. -/
theorem commit_number {s s' : State} (hs : s.Invariant) {step : Step}
    (h : commit s step = .ok s') : s'.config.number = s.config.number := by
  rw [(commit_spec hs h).2.1]

end Cada.BlockTree
