-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Number.Impl
import Cada.BlockTree.Refinement

/-!
# A number for every block: the core does what its specification says

`number_eq`: for every tree, offset and order, the core gives the specification's number, or
refuses what cannot be a block of the tree.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Config numberFrom)

/-- What `numberAt` answers with one word. -/
noncomputable def numberReply (w : UInt64) : Option Nat :=
  if w = 0xffffffffffffffff then none else some w.toNat

/-- The number of a block in root `r`, after the roots before it. -/
theorem numberFrom_at {m : Nat} {b : Block} : ∀ {rs : List Block} {r : Nat} (hr : r < rs.length),
    b.Inside rs[r] → (∀ s (hs : s < rs.length), s < r → ¬ b.Inside rs[s]) →
    numberFrom m b rs = ((rs.take r).map fun s => 2 ^ (s.order - m + 1) - 1).sum +
      (2 ^ (rs[r].order - b.order) - 1 + (b.offset - rs[r].offset) / 2 ^ b.order) := by
  intro rs
  induction rs with
  | nil => intro r hr; cases hr
  | cons q rest ih =>
    intro r hr hi hn
    unfold numberFrom
    cases r with
    | zero =>
      have hi : b.Inside q := hi
      rw [ite_eq_left hi]; simp
    | succ r =>
      rw [ite_eq_right (show ¬ b.Inside q from hn 0 (by simp) (by omega)), ih (r := r) (by simpa using hr) (by simpa using hi)
        fun s hs hlt => hn (s + 1) (by simpa using hs) (by omega)]
      simp [Nat.add_assoc]

/-- Taking one from each of `r` terms, none of them 0. -/
theorem sum_pred (f : Nat → Nat) (hf : ∀ s, 0 < f s) (r : Nat) :
    ((List.range r).map fun s => f s - 1).sum + r = ((List.range r).map f).sum := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Cada.BlockTree.sum_range_succ, Cada.BlockTree.sum_range_succ, ← ih]
    have := hf r; omega

/-- The core's answer is the specification's number, and a refusal for a block that cannot be
one of the tree. -/
theorem number_eq (p : BlockTree) (off ord : UInt64) : numberReply (numberAt p off ord) =
    if p.state.config.Places ⟨off.toNat, ord.toNat⟩ then
      some (p.state.config.number ⟨off.toNat, ord.toNat⟩) else none := by
  have h := p.wf
  have hf := findRoot_spec h off 0 (by simp)
  have roots : p.state.config.roots = (List.range (count p.mem)).map (rootOf p.mem) := by
    simp [Cada.BlockTree.State.config, BlockTree.state, stateOf, Function.comp_def]
  have hmin : p.state.config.minOrder = minOf p.mem := rfl
  have refuse : ¬ p.state.config.Places ⟨off.toNat, ord.toNat⟩ →
      numberReply 0xffffffffffffffff = if p.state.config.Places ⟨off.toNat, ord.toNat⟩ then
        some (p.state.config.number ⟨off.toNat, ord.toNat⟩) else none := by
    intro hn; rw [ite_eq_right hn]; simp [numberReply]
  have holds_off : ∀ r, (⟨off.toNat, ord.toNat⟩ : Block).Inside (rootOf p.mem r) →
      Contains p.mem r off.toNat := by
    intro r ⟨h1, h2⟩
    have := Nat.two_pow_pos ord.toNat
    simp only [Block.stop, Block.size, rootOf] at h1 h2
    exact ⟨h1, by omega⟩
  unfold numberAt
  simp only
  split
  next hr =>
    have hr' : (findRoot p.mem h off 0).toNat < count p.mem := by
      simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have hc := hf.2.1 hr'
    have ha := h.row hr'
    simp only [Mem.get_eq, ha.1, ha.2.1, ha.2.2.1, UInt64.reduceToNat]
    clear hf hr ha
    generalize findRoot p.mem h off 0 = r at hr' hc ⊢
    have el : (p.mem.read (7 + 3 * r.toNat)).toNat = levelOf p.mem r.toNat := rfl
    have en : (p.mem.read 4).toNat = minOf p.mem := rfl
    have ho := h.order _ hr'
    have hlv := (h.room _ hr').level
    have hxo : p.mem.read (6 + 3 * r.toNat) ≤ off := hc.1
    have hd := h.dvd hr'
    have placed : ∀ {x : Block}, x.Inside (rootOf p.mem r.toNat) → x.order ≤ levelOf p.mem r.toNat + minOf p.mem :=
      fun hx => Cada.BlockTree.Block.Inside.order_le hx
    by_cases h1 : p.mem.read 4 ≤ ord ∧ ord - p.mem.read 4 ≤ p.mem.read (7 + 3 * r.toNat)
    · obtain ⟨ek, eq, hn, ej⟩ := h.nodeOf hr' hc h1
      have h1a : minOf p.mem ≤ ord.toNat := h1.1
      have hk : ord.toNat - minOf p.mem ≤ levelOf p.mem r.toNat := by rw [← ek]; exact h1.2
      have hdo : 2 ^ ord.toNat ∣ offsetOf p.mem r.toNat :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd
      have hsh : (((off - p.mem.read (6 + 3 * r.toNat)) >>> ord) <<< ord).toNat =
          (off.toNat - offsetOf p.mem r.toNat) / 2 ^ ord.toNat * 2 ^ ord.toNat := by
        rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show ord.toNat < 64 by omega), eq,
          Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..)
          (Nat.lt_of_le_of_lt (Nat.sub_le ..) off.toNat_lt))
      have hds : (off - p.mem.read (6 + 3 * r.toNat)).toNat =
          off.toNat - offsetOf p.mem r.toNat := toNat_sub hxo
      by_cases h2 : ((off - p.mem.read (6 + 3 * r.toNat)) >>> ord) <<< ord =
          off - p.mem.read (6 + 3 * r.toNat)
      · rw [ite_eq_left ⟨h1.1, h1.2, h2⟩]
        have h2' := congrArg UInt64.toNat h2
        rw [hsh, hds] at h2'
        have hal : (⟨off.toNat, ord.toNat⟩ : Block).Aligned := by
          refine Nat.mod_eq_zero_of_dvd ?_
          show 2 ^ ord.toNat ∣ off.toNat
          have := hc.1
          rw [show off.toNat = offsetOf p.mem r.toNat +
            (off.toNat - offsetOf p.mem r.toNat) / 2 ^ ord.toNat * 2 ^ ord.toNat by omega]
          exact Nat.dvd_add hdo (Nat.dvd_mul_left ..)
        have hpw : 2 ^ (levelOf p.mem r.toNat - (ord.toNat - minOf p.mem)) * 2 ^ ord.toNat =
            2 ^ (levelOf p.mem r.toNat + minOf p.mem) := by rw [← Nat.pow_add]; congr 1; omega
        have hin : (⟨off.toNat, ord.toNat⟩ : Block).Inside (rootOf p.mem r.toNat) := by
          have h3 := Nat.mul_le_mul_right (2 ^ ord.toNat) (Nat.succ_le_of_lt hn)
          rw [Nat.succ_mul, hpw] at h3
          have := hc.1
          exact ⟨this, by simp only [Block.stop, Block.size, rootOf]; omega⟩
        have hpl : p.state.config.Places ⟨off.toNat, ord.toNat⟩ :=
          ⟨hal, h1a, _, by rw [roots]; exact List.mem_map_of_mem (List.mem_range.mpr hr'), hin⟩
        rw [ite_eq_left hpl]
        have hlen : p.state.config.roots.length = count p.mem := by simp [roots]
        have hget : ∀ s (hs : s < p.state.config.roots.length),
            p.state.config.roots[s] = rootOf p.mem s := by intro s hs; simp [roots]
        have hnum := numberFrom_at (m := minOf p.mem) (b := ⟨off.toNat, ord.toNat⟩)
          (rs := p.state.config.roots) (r := r.toNat) (by omega) (by rw [hget]; exact hin)
          (fun s hs hlt hi => by
            rw [hget] at hi
            have := h.contains_unique (by omega) hr' (holds_off s hi) hc
            omega)
        rw [hget] at hnum
        have htake : ((p.state.config.roots.take r.toNat).map fun s =>
            2 ^ (s.order - minOf p.mem + 1) - 1).sum =
            ((List.range r.toNat).map fun s => 2 ^ (levelOf p.mem s + 1) - 1).sum := by
          rw [roots, ← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt hr'),
            List.map_map]
          congr 1
          refine List.map_congr_left fun s _ => ?_
          simp [rootOf]
        rw [htake] at hnum
        have hs := sum_pred (fun s => 2 ^ (levelOf p.mem s + 1)) (fun s => Nat.two_pow_pos _) r.toNat
        have hb := h.packed _ hr'
        have hw := (h.room _ hr').word
        have hfew := h.few
        have hpos := Nat.two_pow_pos (levelOf p.mem r.toNat - (ord.toNat - minOf p.mem))
        have hple : 2 ^ (levelOf p.mem r.toNat - (ord.toNat - minOf p.mem)) ≤ 2 ^ levelOf p.mem r.toNat :=
          Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
        have hp2 : 2 ^ (levelOf p.mem r.toNat + 1) = 2 ^ levelOf p.mem r.toNat * 2 := Nat.pow_succ ..
        have ea : (p.mem.read (8 + 3 * r.toNat)).toNat = baseOf p.mem r.toNat := rfl
        have hc3 : (7 + 3 * p.mem.read 5 + r).toNat = 7 + 3 * count p.mem + r.toNat := by
          have : (p.mem.read 5).toNat = count p.mem := rfl
          rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, this]
          simp; omega
        have hq := Nat.lt_of_lt_of_le hn hple
        have hsum : (p.mem.read (8 + 3 * r.toNat) + (single (p.mem.read (7 + 3 * r.toNat) -
            (ord - p.mem.read 4)) + (off - p.mem.read (6 + 3 * r.toNat)) >>> ord)).toNat =
            baseOf p.mem r.toNat + (2 ^ (levelOf p.mem r.toNat - (ord.toNat - minOf p.mem)) +
              (off.toNat - offsetOf p.mem r.toNat) / 2 ^ ord.toNat) := by
          rw [UInt64.toNat_add, ej, ea]
          exact Nat.mod_eq_of_lt (by omega)
        have hval := toNat_sub (a := p.mem.read (8 + 3 * r.toNat) +
          (single (p.mem.read (7 + 3 * r.toNat) - (ord - p.mem.read 4)) +
            (off - p.mem.read (6 + 3 * r.toNat)) >>> ord)) (b := 7 + 3 * p.mem.read 5 + r)
          (by rw [UInt64.le_iff_toNat_le, hsum, hc3]; omega)
        rw [hsum, hc3] at hval
        unfold numberReply
        rw [ite_eq_right fun e => by rw [e] at hval; simp at hval; omega, hval]
        congr 1
        unfold Config.number
        rw [hmin, hnum]
        have ed : (rootOf p.mem r.toNat).order - ord.toNat =
            levelOf p.mem r.toNat - (ord.toNat - minOf p.mem) := by simp only [rootOf]; omega
        have eo : (rootOf p.mem r.toNat).offset = offsetOf p.mem r.toNat := rfl
        simp only [ed, eo]
        omega
      · rw [ite_eq_right fun h' => h2 h'.2.2]
        refine refuse fun ⟨h5, _⟩ => h2 (UInt64.toNat_inj.mp ?_)
        rw [hsh, hds]
        exact Nat.div_mul_cancel (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h5) hdo)
    · rw [ite_eq_right fun h' => h1 ⟨h'.1, h'.2.1⟩]
      refine refuse fun ⟨_, h3, q, h4, h5⟩ => h1 ?_
      rw [roots] at h4
      obtain ⟨s, h8, rfl⟩ := List.mem_map.mp h4
      obtain rfl := h.contains_unique (List.mem_range.mp h8) hr' (holds_off s h5) hc
      have h6 := placed h5
      have h7 : p.mem.read 4 ≤ ord := h3
      simp only at h6
      exact ⟨h7, by rw [UInt64.le_iff_toNat_le, toNat_sub h7, el, en]; omega⟩
  next hr =>
    have hr' : ¬ (findRoot p.mem h off 0).toNat < count p.mem := by
      simpa [count, UInt64.lt_iff_toNat_lt] using hr
    refine refuse fun ⟨_, _, q, h4, h5⟩ => ?_
    rw [roots] at h4
    obtain ⟨s, h8, rfl⟩ := List.mem_map.mp h4
    exact hf.2.2 (Nat.le_of_not_lt hr') s (by simp) (List.mem_range.mp h8) (holds_off s h5)

end Cada.Core.BlockTree
