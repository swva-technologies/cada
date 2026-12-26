-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Refinement.Tree

/-!
# One root's tree: its free blocks and its bytes

The free blocks of a tree are pairwise disjoint, its free and live blocks add up to its size,
and `room`: if every live block has order `k` or more and the tree is not full, one more
block of order `k` can be made.
-/

namespace Cada

theorem bytes_perm {as bs : List Block} (h : as.Perm bs) : bytes as = bytes bs :=
  (h.map _).sum_nat

namespace BlockTree.Tree

theorem free_disjoint {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base →
    (t.freeBlocks base o).Pairwise Block.Disjoint := by
  induction t with
  | free => intros; simp [freeBlocks]
  | live => intros; simp [freeBlocks]
  | node l u ihl ihu =>
    intro base o ⟨_, hl, hu⟩ hd
    refine List.pairwise_append.mpr
      ⟨ihl hl (two_pow_dvd_pred hd), ihu hu (dvd_upper hd), fun a ha b hb => ?_⟩
    exact halves_disjoint (free_within l hl (two_pow_dvd_pred hd) a ha)
      (free_within u hu (dvd_upper hd) b hb)

/-- Every byte of the root is in exactly one leaf. -/
theorem bytes_eq {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    bytes (t.liveBlocks base o) + bytes (t.freeBlocks base o) = 2 ^ o := by
  induction t with
  | free => intros; simp [liveBlocks, freeBlocks, Block.size]
  | live => intros; simp [liveBlocks, freeBlocks, Block.size]
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩
    have h1 := ihl (base := base) hl
    have h2 := ihu (base := base + 2 ^ (o - 1)) hu
    have := two_pow_pred (o := o) (by omega)
    simp only [liveBlocks, freeBlocks, bytes_append]; omega

/-! ## Room under a floor -/

/-- If every live block has order at least `k` and the tree is not full, there
is room for one more of order `k`. -/
theorem room {m k : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base →
    k ≤ o → (∀ l ∈ t.liveBlocks base o, k ≤ l.order) → bytes (t.liveBlocks base o) < 2 ^ o →
    (∃ f ∈ t.freeBlocks base o, k ≤ f.order) ∨ (t.region k base o).isSome := by
  induction t with
  | free =>
    intro base o _ _ hk _ _
    exact Or.inl ⟨⟨base, o⟩, by simp [freeBlocks], hk⟩
  | live => intro base o _ _ _ _ h; simp [liveBlocks, Block.size] at h
  | node l u ihl ihu =>
    intro base o hw hd hk hall hlt
    have hw' := hw
    obtain ⟨ho, hl, hu⟩ := hw
    have hdl := two_pow_dvd_pred hd
    have hdu := dvd_upper hd
    have hs := two_pow_pred (o := o) (by omega)
    rcases Nat.lt_or_ge k o with hko | hko
    · simp only [liveBlocks, bytes_append] at hlt
      simp only [liveBlocks, List.mem_append] at hall
      unfold region
      rw [ite_eq_right (by omega)]
      rcases Nat.lt_or_ge (bytes (l.liveBlocks base (o - 1))) (2 ^ (o - 1)) with hb | hb
      · rcases ihl hl hdl (by omega) (fun x hx => hall x (Or.inl hx)) hb with ⟨f, hf, h⟩ | h
        · exact Or.inl ⟨f, by simp [freeBlocks, hf], h⟩
        · right; simp [h]
      · rcases ihu hu hdu (by omega) (fun x hx => hall x (Or.inr hx)) (by omega) with
          ⟨f, hf, h⟩ | h
        · exact Or.inl ⟨f, by simp [freeBlocks, hf], h⟩
        · right; simp [h]
    · right
      have hoe : o = k := by omega
      have hnil : (node l u).liveBlocks base o = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro x hx
        have h1 := hall x hx
        simp only [liveBlocks, List.mem_append] at hx
        rcases hx with hx | hx
        · have := (live_within l hl hdl x hx).2.2.2.2; omega
        · have := (live_within u hu hdu x hx).2.2.2.2; omega
      unfold region
      rw [ite_eq_left hoe, ite_eq_left ((isFree_iff _ base o).mpr hnil)]
      rfl

end BlockTree.Tree

end Cada
