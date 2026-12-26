-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Spec

/-!
# Facts about a tree that the code rests on

Halves of a block are aligned, an update of a block goes down into the half that holds it,
and a merge that `firstMerge` finds can be made.
-/

namespace Cada

theorem two_pow_pred {o : Nat} (h : 0 < o) : 2 ^ o = 2 ^ (o - 1) + 2 ^ (o - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, o = n + 1 := ⟨o - 1, by omega⟩
  simp [Nat.pow_succ]; omega

theorem two_pow_dvd_pred {o b : Nat} (h : 2 ^ o ∣ b) : 2 ^ (o - 1) ∣ b :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le o 1)) h

namespace BlockTree.Tree

/-- A block lies in the half-open range the tree covers, aligned, with an order
between the smallest and the tree's own. -/
def Within (m base o : Nat) (b : Block) : Prop :=
  base ≤ b.offset ∧ b.offset + 2 ^ b.order ≤ base + 2 ^ o ∧ 2 ^ b.order ∣ b.offset ∧
    m ≤ b.order ∧ b.order ≤ o

theorem Within.lower {m base o : Nat} {b : Block} (ho : 0 < o) (h : Within m base (o - 1) b) :
    Within m base o b := by
  have := two_pow_pred ho
  unfold Within at *; omega

theorem Within.upper {m base o : Nat} {b : Block} (ho : 0 < o)
    (h : Within m (base + 2 ^ (o - 1)) (o - 1) b) : Within m base o b := by
  have := two_pow_pred ho
  unfold Within at *; omega

theorem dvd_upper {base o : Nat} (h : 2 ^ o ∣ base) : 2 ^ (o - 1) ∣ base + 2 ^ (o - 1) :=
  Nat.dvd_add (two_pow_dvd_pred h) (Nat.dvd_refl _)

/-- Descending past a node towards a block of its lower half. -/
theorem update_lower {target : Block} {f : Tree → Option Tree} {m base o : Nat} {l u : Tree}
    (ho : 0 < o) (hw : Within m base (o - 1) target) :
    (node l u).update target f base o = (l.update target f base (o - 1)).map (node · u) := by
  have hlt : target.offset < base + 2 ^ (o - 1) := by
    have := Nat.two_pow_pos target.order
    unfold Within at hw; omega
  rw [update, ite_eq_right (by unfold Within at hw; omega)]
  simp [hlt]

/-- Descending past a node towards a block of its upper half. -/
theorem update_upper {target : Block} {f : Tree → Option Tree} {m base o : Nat} {l u : Tree}
    (hw : Within m (base + 2 ^ (o - 1)) (o - 1) target) :
    (node l u).update target f base o =
      (u.update target f (base + 2 ^ (o - 1)) (o - 1)).map (node l ·) := by
  have hge : ¬ target.offset < base + 2 ^ (o - 1) := by unfold Within at hw; omega
  rw [update, ite_eq_right (by unfold Within at hw; omega)]
  simp [hge]

end BlockTree.Tree

namespace BlockTree

open Tree
namespace Tree

/-! ## Merges in idle time -/

/-- A first merge is a merge that can be made, and it leaves one divided block fewer. -/
theorem firstMerge_step {m : Nat} (t : Tree) : ∀ {base o : Nat} {p : Block}, t.WellFormed m o →
    2 ^ o ∣ base → t.firstMerge base o = some p → Within (m + 1) base o p ∧
      ∃ t', t.update p (Step.apply m (.merge p)) base o = some t' ∧ t'.nodes + 1 = t.nodes := by
  induction t with
  | free | live => intro _ _ _ _ _ h; simp [firstMerge] at h
  | node l u ihl ihu =>
    intro base o p ⟨ho, hl, hu⟩ hd h
    have hdl := two_pow_dvd_pred hd
    have hdu := dvd_upper hd
    by_cases hb : l = .free ∧ u = .free
    · obtain ⟨rfl, rfl⟩ := hb
      simp only [firstMerge, Option.some.injEq] at h
      subst h
      exact ⟨⟨Nat.le_refl _, Nat.le_refl _, hd, ho, Nat.le_refl _⟩,
        .free, by simp [update, Step.apply], rfl⟩
    · rw [show (node l u).firstMerge base o = (l.firstMerge base (o - 1)).or
        (u.firstMerge (base + 2 ^ (o - 1)) (o - 1)) by
          cases l <;> cases u <;> simp_all [firstMerge]] at h
      rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · obtain ⟨h2, l', h3, h4⟩ := ihl hl hdl h
        exact ⟨h2.lower (by omega), node l' u, by rw [update_lower (by omega) h2, h3]; rfl,
          by simp only [nodes]; omega⟩
      · obtain ⟨h2, u', h3, h4⟩ := ihu hu hdu h
        exact ⟨h2.upper (by omega), node l u', by rw [update_upper h2, h3]; rfl,
          by simp only [nodes]; omega⟩

end Tree

end BlockTree

end Cada
