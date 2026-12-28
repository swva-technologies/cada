-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Impl.Place
import Cada.BlockTree.Impl.Splits
import Cada.BlockTree.Impl.Start
import Cada.BlockTree.Refinement.Tree

/-!
# What the block tree's loops compute

Each loop of the core is described here by a count over the trees: the room for blocks of
one order in `rooms_spec`, the free blocks of one order in `leaves_spec`, the divided blocks
in `dividedFrom_spec`, and the most there can be in `mostFrom_spec`. `startMem_spec` says
which trees a start writes.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree Step State Config)

/-! ## The answer words -/

theorem Quiet.trans {a b c : Mem} (h : Quiet a b) (h' : Quiet b c) : Quiet a c :=
  ⟨h'.1.trans h.1, fun q hq => (h'.2 q hq).trans (h.2 q hq)⟩

end Cada.Core.BlockTree

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree State Config)
-- Lean would move constants into its module initialiser, which never runs in a
-- linked core.
set_option compiler.extract_closed false

/-! ## Starting -/

/-- The configuration the caller wrote. -/
noncomputable def configIn (m : Mem) (mn n : UInt64) : Config :=
  ⟨mn.toNat, (List.range n.toNat).map fun r => ⟨offsetOf m r, orderIn m r⟩⟩

/-- What the core needs of a configuration beyond what the specification does. -/
def Supported (c : Config) : Prop :=
  c.roots.length ≤ 65536 ∧ ∀ r ∈ c.roots, r.order ≤ 63 ∧ r.order - c.minOrder ≤ 30

/-- Words a configuration needs: the table and the trees. -/
noncomputable def wordsOf (c : Config) : Nat :=
  6 + 3 * c.roots.length + (c.roots.map fun r => 2 ^ (r.order - c.minOrder + 1)).sum

theorem placeOf_sum (m : Mem) (mn n : Nat) : ∀ r, placeOf m mn n r = 6 + 3 * n +
    ((List.range r).map fun s => 2 ^ (orderIn m s - mn + 1)).sum := by
  intro r
  induction r with
  | zero => simp [placeOf]
  | succ r ih => simp only [placeOf, ih, List.range_succ, List.map_append, List.sum_append_nat]; simp; omega

theorem wordsOf_configIn (m : Mem) (mn n : UInt64) :
    wordsOf (configIn m mn n) = placeOf m mn.toNat n.toNat n.toNat := by
  rw [placeOf_sum]; simp [wordsOf, configIn, Function.comp_def]

/-- The roots the core can manage are those the specification allows, within its
limits. -/
theorem rootOk_iff {m : Mem} {mn n : UInt64} (hn : n.toNat ≤ 65536) :
    (∀ s < n.toNat, RootOk m mn.toNat s) ↔
      (configIn m mn n).Valid ∧ Supported (configIn m mn n) := by
  constructor
  · intro h
    have hstop : ∀ r s, r < s → s < n.toNat → offsetOf m r + 2 ^ orderIn m r ≤ offsetOf m s := by
      intro r s hrs
      induction s with
      | zero => omega
      | succ s ih =>
        intro hs
        have h1 := (h (s + 1) hs).2.2.2.2 (by omega)
        rw [Nat.add_sub_cancel] at h1
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hrs) with e | e
        · subst e; exact h1
        · have := ih e (by omega); have := Nat.two_pow_pos (orderIn m s); omega
    refine ⟨⟨?_, ?_⟩, by simpa [configIn] using hn, ?_⟩
    · intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨h1, h2, _, h4, _⟩ := h r (List.mem_range.mp hr)
      exact ⟨Nat.mod_eq_zero_of_dvd h4, h1,
        root_below (m.read (6 + 3 * r)).toNat_lt h2 h4⟩
    · simp only [configIn, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro r s _ hs hrs
      exact hstop r s hrs (List.mem_range.mp hs)
    · intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨_, h2, h3, _⟩ := h r (List.mem_range.mp hr)
      exact ⟨h2, h3⟩
  · rintro ⟨⟨h1, h2⟩, _, h3⟩ s hs
    have hm : (⟨offsetOf m s, orderIn m s⟩ : Block) ∈ (configIn m mn n).roots :=
      List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
    obtain ⟨a1, a2, _⟩ := h1 _ hm
    obtain ⟨b1, b2⟩ := h3 _ hm
    refine ⟨a2, b1, b2, Nat.dvd_of_mod_eq_zero a1, fun h0 => ?_⟩
    rw [List.pairwise_iff_getElem] at h2
    have := h2 (s - 1) s (by simp [configIn]; omega) (by simpa [configIn] using hs) (by omega)
    simpa [configIn, Block.Before, Block.stop, Block.size] using this

/-- What `startMem` leaves behind. -/
theorem startMem_spec (mn n len : UInt64) (s : Roots len) :
    let c := configIn s.mem mn n
    ((startMem mn n len s).read 0 = 0 ∧ c.Valid ∧ Supported c ∧ wordsOf c ≤ len.toNat ∧
        Wf (startMem mn n len s) ∧ stateOf (startMem mn n len s) = ⟨c.minOrder, c.roots.map (·, .free)⟩) ∨
      ((startMem mn n len s).read 0 = 1 ∧ ¬ (c.Valid ∧ Supported c)) ∨
      ((startMem mn n len s).read 0 = 6 ∧ len.toNat < wordsOf c ∧
        ((startMem mn n len s).read 1).toNat ≤ wordsOf c ∧
        len.toNat < ((startMem mn n len s).read 1).toNat) := by
  intro c
  have hs := s.room; have hh := s.head; have hz := s.small
  by_cases h1 : n ≤ 65536
  rotate_left
  · refine .inr (.inl ⟨by unfold startMem; simp only; rw [dite_eq_right h1, read_status], ?_⟩)
    rintro ⟨_, h2, _⟩
    exact h1 (by rw [UInt64.le_iff_toNat_le]; simpa [c, configIn] using h2)
  have h1' : n.toNat ≤ 65536 := h1
  have et : (6 + (n + n + n)).toNat = 6 + 3 * n.toNat := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have hw : wordsOf c = placeOf s.mem mn.toNat n.toNat n.toNat := wordsOf_configIn ..
  by_cases h2 : 6 + (n + n + n) ≤ len
  rotate_left
  · have h2' : ¬ (6 + (n + n + n)).toNat ≤ len.toNat := h2
    have hle : 6 + 3 * n.toNat ≤ wordsOf c := by rw [hw, placeOf_sum]; omega
    refine .inr (.inr ?_)
    have e : startMem mn n len s = tooLittle s.mem (by omega) (6 + (n + n + n)) := by
      unfold startMem; simp only; rw [dite_eq_left h1, dite_eq_right h2]
    rw [e]
    refine ⟨by simp [tooLittle, Mem.read_set], by omega, ?_, ?_⟩ <;>
      simp only [tooLittle, Mem.read_set, UInt64.reduceToNat] <;>
      rw [ite_eq_right (by decide), ite_eq_left trivial, et] <;> omega
  have h2' : (6 + (n + n + n)).toNat ≤ len.toNat := h2
  have sv := survey_spec (m := s.mem) (mn := mn) (n := n) (by omega) h1' 0 (6 + (n + n + n)) 0
    (by simp) (fun s h => absurd h (by simp)) (by simp [et, placeOf]) (fun h => absurd h (by simp))
  rcases sv with ⟨h3, r, hr, hbad⟩ | ⟨h3, hok⟩
  · refine .inr (.inl ⟨?_, fun hc => hbad ((rootOk_iff h1').mpr hc r hr)⟩)
    unfold startMem; simp only
    rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, read_status]
  have h30 : ¬ survey s.mem mn n 0 (6 + (n + n + n)) 0 (by omega) h1' = 0 := by
    intro e; rw [e, placeOf_sum] at h3; simp at h3; omega
  by_cases h4 : survey s.mem mn n 0 (6 + (n + n + n)) 0 (by omega) h1' ≤ len
  rotate_left
  · have h4' : ¬ (survey s.mem mn n 0 (6 + (n + n + n)) 0 (by omega) h1').toNat ≤ len.toNat := h4
    refine .inr (.inr ?_)
    have e : startMem mn n len s = tooLittle s.mem (by omega)
        (survey s.mem mn n 0 (6 + (n + n + n)) 0 (by omega) h1') := by
      unfold startMem; simp only; rw [dite_eq_left h1, dite_eq_left h2, dite_eq_right h30,
        dite_eq_right h4]
    rw [e]
    refine ⟨by simp [tooLittle, Mem.read_set], by omega, ?_, ?_⟩ <;>
      simp only [tooLittle, Mem.read_set, UInt64.reduceToNat] <;>
      rw [ite_eq_right (by decide), ite_eq_left trivial] <;> omega
  have h4' : (survey s.mem mn n 0 (6 + (n + n + n)) 0 (by omega) h1').toNat ≤ len.toNat := h4
  have hf : Fit s.mem mn n := ⟨h1', hok, by omega⟩
  have hl : Laying s.mem s.mem mn n 0 (6 + (n + n + n)) := by
    refine ⟨hf, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, ?_, ?_, ?_⟩, by simp, by simp [et, placeOf], s.small⟩ <;>
      exact fun _ h => absurd h (by simp)
  have L := lay_spec (m0 := s.mem) s.mem 0 (6 + (n + n + n)) ⟨_, hl⟩ hl
  obtain ⟨m, hm⟩ : ∃ m, m = startMem mn n len s := ⟨_, rfl⟩
  have e := hm
  unfold startMem at e; simp only at e
  rw [dite_eq_left h1, dite_eq_left h2, dite_eq_right h30, dite_eq_left h4] at e
  rw [← hm]
  have es : m.size = s.mem.size := by rw [e]; simpa using L.size
  have r0 : m.read 0 = 0 := by rw [e]; simp [Mem.read_set]
  have r4 : m.read 4 = mn := by rw [e]; simp [Mem.read_set]
  have r5 : m.read 5 = n := by rw [e]; simp [Mem.read_set]
  have rq : ∀ q, 6 ≤ q → m.read q = (lay s.mem mn n 0 (6 + (n + n + n)) ⟨_, hl⟩).read q := by
    intro q hq; rw [e]; simp only [Mem.read_set, UInt64.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  clear e hm
  have en : count m = n.toNat := by unfold count; rw [r5]
  have em : minOf m = mn.toNat := by unfold minOf; rw [r4]
  have eo : ∀ r < n.toNat, offsetOf m r = offsetOf s.mem r := by
    intro r hr; unfold offsetOf; rw [rq _ (by omega), L.offset r hr]
  have el : ∀ r < n.toNat, levelOf m r = orderIn s.mem r - mn.toNat := by
    intro r hr; rw [← L.level r hr]; unfold levelOf; rw [rq _ (by omega)]
  have eb : ∀ r < n.toNat, baseOf m r = placeOf s.mem mn.toNat n.toNat r := by
    intro r hr; rw [← L.base r hr]; unfold baseOf; rw [rq _ (by omega)]
  have low : ∀ r < n.toNat, 6 + 3 * n.toNat ≤ placeOf s.mem mn.toNat n.toNat r := fun r hr =>
    (placeOf_le s.mem mn.toNat n.toNat r fun q hq => (hok q (by omega)).2.2.1).1
  have eh : ∀ r < n.toNat, Holds m (baseOf m r) 1 (levelOf m r) .free := by
    intro r hr
    rw [eb r hr, el r hr]
    exact (L.holds r hr).frame fun j _ => rq _ (by have := low r hr; omega)
  have etr : ∀ r < n.toNat, treeOf m r = .free := fun r hr =>
    (eh r hr).treeAt_eq (by rw [el r hr]; exact (hok r hr).2.2.1)
  have ert : ∀ r < n.toNat, rootOf m r = ⟨offsetOf s.mem r, orderIn s.mem r⟩ := by
    intro r hr; unfold rootOf; rw [eo r hr, el r hr, em]
    congr 1; have := (hok r hr).1; omega
  have est : stateOf m = ⟨c.minOrder, c.roots.map (·, .free)⟩ := by
    simp only [stateOf, en, em, c, configIn, List.map_map]
    congr 1
    exact List.map_congr_left fun r hr => by
      have hr := List.mem_range.mp hr
      simp [ert r hr, etr r hr]
  have hv := (rootOk_iff h1').mp hok
  refine .inl ⟨r0, hv.1, hv.2, by omega, ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, est⟩
  · intro r hr; rw [en] at hr; rw [el r hr, em]; have := hok r hr; unfold RootOk at this; omega
  · intro r hr; rw [en] at hr
    have h5 := placeOf_mono s.mem mn.toNat n.toNat hr
    have h6 := (hok r hr).2.2.1
    rw [eb r hr, el r hr]
    exact ⟨by omega, by omega, h6⟩
  · intro r hr; rw [en] at hr; rw [en, eb r hr]; exact low r hr
  · intro r q hrq hq; rw [en] at hq
    rw [eb r (by omega), el r (by omega), eb q hq]; exact placeOf_mono _ _ _ hrq
  · intro r hr; rw [en] at hr
    rw [en, eb r hr, placeOf_sum]
    congr 2
    exact List.map_congr_left fun q hq => by rw [el q (by have := List.mem_range.mp hq; omega)]
  · intro r hr; rw [en] at hr; rw [etr r hr]; exact eh r hr
  · have : (stateOf m).config = c := by
      rw [est]; simp [State.config, Function.comp_def]
    rw [this]; exact hv.1

end Cada.Core.BlockTree

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree)

/-! ## The room in one tree -/

/-- How many blocks of level `t` the wholly free regions of a tree of level `l` hold. -/
noncomputable def roomOf (t l : Nat) (s : Tree) : Nat :=
  if s.isFree then (if t ≤ l then 2 ^ (l - t) else 0)
  else match s with
    | .node u v => roomOf t (l - 1) u + roomOf t (l - 1) v
    | _ => 0

theorem roomOf_free {t l : Nat} {s : Tree} (hs : s.isFree = true) (h : t ≤ l) :
    roomOf t l s = 2 ^ (l - t) := by unfold roomOf; rw [ite_eq_left hs, ite_eq_left h]

theorem roomOf_le {t : Nat} (s : Tree) : ∀ {l : Nat}, s.WellFormed 0 l →
    roomOf t l s * 2 ^ t ≤ 2 ^ l := by
  have whole : ∀ (s : Tree) {l : Nat}, s.isFree = true → roomOf t l s * 2 ^ t ≤ 2 ^ l := by
    intro s l h
    unfold roomOf
    rw [ite_eq_left h]
    split
    · rw [← Nat.pow_add, Nat.sub_add_cancel (by assumption)]; exact Nat.le_refl _
    · simp
  induction s with
  | free => intro l _; exact whole _ rfl
  | live => intro l _; simp [roomOf, Tree.isFree]
  | node u v hu hv =>
    intro l ⟨h0, h1, h2⟩
    by_cases h : (Tree.node u v).isFree = true
    · exact whole _ h
    · unfold roomOf
      rw [ite_eq_right h, Nat.add_mul, Cada.two_pow_pred (o := l) (by omega)]
      exact Nat.add_le_add (hu h1) (hv h2)

/-- Without a region of level `t` or more there is no room. -/
theorem roomOf_zero {t : Nat} (s : Tree) : ∀ {l : Nat}, s.WellFormed 0 l →
    (∀ b, t ≤ b → hasRegion l b s = false) → roomOf t l s = 0 := by
  induction s with
  | free =>
    intro l _ h
    have : ¬ t ≤ l := fun hl => by have := h l hl; simp [hasRegion] at this
    simp [roomOf, Tree.isFree, this]
  | live => intro l _ _; simp [roomOf, Tree.isFree]
  | node u v hu hv =>
    intro l hw h
    have hf : ¬ (Tree.node u v).isFree = true ∨ ¬ t ≤ l := by
      by_cases hl : t ≤ l
      · left; rw [← hasRegion_top hw, h l hl]; decide
      · exact .inr hl
    unfold roomOf
    by_cases hf' : (Tree.node u v).isFree = true
    · rw [ite_eq_left hf', ite_eq_right (hf.resolve_left (not_not_intro hf'))]
    · rw [ite_eq_right hf']
      have hu' := hu hw.2.1 fun b hb => by
        have := h b hb; simp only [hasRegion, Bool.or_eq_false_iff] at this; exact this.1.1
      have hv' := hv hw.2.2 fun b hb => by
        have := h b hb; simp only [hasRegion, Bool.or_eq_false_iff] at this; exact this.1.2
      simp only [hu', hv']

/-- It is the specification's room, counted in blocks. -/
theorem roomOf_bytes {t mn : Nat} (s : Tree) : ∀ {x l : Nat}, s.WellFormed 0 l →
    bytes (s.regions (t + mn) x (l + mn)) = roomOf t l s * 2 ^ (t + mn) := by
  have whole : ∀ (s : Tree) {x l : Nat}, s.isFree = true →
      bytes (s.regions (t + mn) x (l + mn)) = roomOf t l s * 2 ^ (t + mn) := by
    intro s x l h
    unfold roomOf Tree.regions
    rw [ite_eq_left h, ite_eq_left h]
    by_cases hl : t ≤ l
    · rw [ite_eq_left hl, ite_eq_left (by omega), ← Nat.pow_add]
      simp only [bytes_cons, bytes_nil, Block.size, Nat.add_zero]
      congr 1; omega
    · rw [ite_eq_right hl, ite_eq_right (by omega)]; simp
  induction s with
  | free => intro x l _; exact whole _ rfl
  | live => intro x l _; simp [roomOf, Tree.regions, Tree.isFree]
  | node u v hu hv =>
    intro x l ⟨h0, h1, h2⟩
    by_cases h : (Tree.node u v).isFree = true
    · exact whole _ h
    · unfold roomOf Tree.regions
      rw [ite_eq_right h, ite_eq_right h, bytes_append, show l + mn - 1 = l - 1 + mn by omega,
        hu h1, hv h2,
        Nat.add_mul]

/-- What `roomIn` still has to count. -/
abbrev RoomLeft (m : Mem) (a l t : Nat) (j k n : Nat) : Prop :=
  ∃ y, Rest m a l 0 0 (fun k _ s => roomOf t k s) (· + ·) 0 j k y n

theorem roomIn_spec {m : Mem} (a l t : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64)
    (up : Bool) (hj : InTree j.toNat k.toNat l.toNat) (ht : t.toNat ≤ k.toNat) : ∀ {n : Nat},
    RoomLeft m a.toNat l.toNat t.toNat j.toNat k.toNat n →
    (up = true → acc.toNat + n < 2 ^ 64 → (roomIn m a l t h j k acc up hj).toNat = acc.toNat + n) ∧
    (up = false → ∀ s, Holds m a.toNat j.toNat k.toNat s →
      acc.toNat + roomOf t.toNat k.toNat s + n < 2 ^ 64 →
      (roomIn m a l t h j k acc up hj).toNat = acc.toNat + roomOf t.toNat k.toNat s + n) := by
  induction j, k, acc, up, hj using roomIn.induct (m := m) (a := a) (l := l) (t := t) (h := h) with
  | case1 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨v, n', hv, hr', rfl⟩ := hr.across hk ((toNat_even j).mp he)
    have e := (hj.across hk he).1
    rw [← e] at hv hr'
    rw [roomIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_left he,
      (ih ht ⟨_, hr'⟩).2 rfl v hv (by omega)]
    omega
  | case2 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨y', hr'⟩ := hr.up hk (fun e => he ((toNat_even j).mpr e))
    rw [← hu.1, ← hu.2.1] at hr'
    rw [roomIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_right he]
    exact (ih (by rw [hu.1]; omega) ⟨_, hr'⟩).1 rfl hb
  | case3 j k acc hj hk =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    have := hr.done (Nat.le_of_not_lt hk)
    rw [roomIn, dite_eq_left rfl, dite_eq_right hk, this]; rfl
  | case4 j k acc up hj hup w hc ih =>
    intro n hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have e31 : (31 + k).toNat = 31 + k.toNat := by rw [UInt64.toNat_add]; simp; omega
    have hc' := hc
    rw [test_eq (by omega), e31] at hc'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ hl).2, hasRegion_top hm.fits] at hc'
    rw [roomOf_free hc' ht] at hb ⊢
    have e1 : (single (k - t)).toNat = 2 ^ (k.toNat - t.toNat) := by
      have := toNat_sub (a := k) (b := t) ht
      rw [toNat_single (by omega), this]
    have e2 : (acc + single (k - t)).toNat = acc.toNat + 2 ^ (k.toNat - t.toNat) := by
      rw [UInt64.toNat_add, e1]; omega
    rw [roomIn, dite_eq_right hup]
    exact (ite_eq_left hc).symm ▸ ((ih ht hr).1 rfl (by rw [e2]; exact hb)).trans (by rw [e2])
  | case5 j k acc up hj hup w hc hk hk' ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have htk : t.toNat < k.toNat := hk.1
    have e31 : (31 + k).toNat = 31 + k.toNat := by rw [UInt64.toNat_add]; simp; omega
    have hc' := hc
    rw [test_eq (by omega), e31] at hc'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ hl).2, hasRegion_top hm.fits] at hc'
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hr1 := (someRegion_eq (by omega)).mp hk.2
    obtain ⟨b, hb1, hb2, hb3⟩ := hr1
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ hb2).2] at hb3
    cases s with
    | free => simp [Tree.isFree] at hc'
    | live => simp [hasRegion] at hb3
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      have er : roomOf t.toNat k.toNat (.node u v) =
          roomOf t.toNat (k.toNat - 1) u + roomOf t.toNat (k.toNat - 1) v := by
        conv => lhs; unfold roomOf
        rw [ite_eq_right hc']
      rw [er] at hb ⊢
      have ek : k.toNat - 1 + 1 = k.toNat := by omega
      rw [← ek] at hr
      have hl' := hr.lower (k := k.toNat - 1) hv
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hl'
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hu
      have := (ih (by rw [pred_toNat hk']; omega) ⟨_, hl'⟩).2 rfl u hu
        (by rw [pred_toNat hk']; omega)
      rw [roomIn, dite_eq_right hup]
      refine (ite_eq_right hc).symm ▸ (dite_eq_left hk).symm ▸ this.trans ?_
      rw [pred_toNat hk']; omega
  | case6 j k acc up hj hup w hc hk ih =>
    intro n hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have e31 : (31 + k).toNat = 31 + k.toNat := by rw [UInt64.toNat_add]; simp; omega
    have hc' := hc
    rw [test_eq (by omega), e31] at hc'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ hl).2] at hc'
    have hz : roomOf t.toNat k.toNat s = 0 := by
      refine roomOf_zero s hm.fits fun b hb => ?_
      rw [Bool.eq_false_iff]
      intro hr
      have hbk := hasRegion_le s hr
      rcases Nat.eq_or_lt_of_le hbk with rfl | hlt
      · exact hc' hr
      · refine hk ⟨show t.toNat < k.toNat by omega, (someRegion_eq (by omega)).mpr
          ⟨b, hb, by omega, ?_⟩⟩
        simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
          (bit_nodeWord s hl hm.fits b (by omega)).2]
        exact hr
    rw [hz] at hb ⊢
    rw [roomIn, dite_eq_right hup]
    exact (ite_eq_right hc).symm ▸ (dite_eq_right hk).symm ▸ (ih ht hr).1 rfl hb

/-! ## The room in all trees -/

/-- The room in the roots from `r` on. -/
noncomputable def roomFrom (m : Mem) (t r : Nat) : Nat :=
  ((List.range' r (count m - r)).map fun s => roomOf t (levelOf m s) (treeOf m s)).sum

theorem roomFrom_step {m : Mem} {t r : Nat} (h : r < count m) :
    roomFrom m t r = roomOf t (levelOf m r) (treeOf m r) + roomFrom m t (r + 1) := by
  unfold roomFrom
  rw [show count m - r = count m - (r + 1) + 1 by omega, List.range'_succ, List.map_cons,
    List.sum_cons]

theorem roomFrom_end {m : Mem} {t r : Nat} (h : count m ≤ r) : roomFrom m t r = 0 := by
  unfold roomFrom; rw [show count m - r = 0 by omega]; rfl

theorem roomFrom_le {m : Mem} (h : Wf m) (t : Nat) : ∀ (d r : Nat), count m - r = d →
    roomFrom m t r * 2 ^ t ≤ d * 2 ^ 30 := by
  intro d
  induction d with
  | zero => intro r hd; rw [roomFrom_end (by omega)]; simp
  | succ d ih =>
    intro r hd
    have hr : r < count m := by omega
    have h1 := ih (r + 1) (by omega)
    have h2 := roomOf_le (t := t) _ (h.holds r hr).fits
    have h3 : 2 ^ levelOf m r ≤ 2 ^ 30 :=
      Nat.pow_le_pow_right (by decide) (h.room r hr).level
    rw [roomFrom_step hr, Nat.add_mul, Nat.succ_mul]; omega

theorem rooms_spec {m : Mem} (h : Wf m) (t r acc : UInt64)
    (hb : acc.toNat + roomFrom m t.toNat r.toNat < 2 ^ 64) :
    (rooms m h t r acc).toNat = acc.toNat + roomFrom m t.toNat r.toNat := by
  induction r, acc using rooms.induct (m := m) (h := h) (t := t) with
  | case1 r acc hr hr' ha hm hc ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hc' : t.toNat ≤ levelOf m r.toNat := by
      have : t.toNat ≤ _ := hc
      rw [Mem.get_eq, ha.2.1] at this; exact this
    rw [roomFrom_step hr'] at hb ⊢
    have el : (m.get (row r + 1) (by omega)).toNat = levelOf m r.toNat := by
      rw [Mem.get_eq, ha.2.1]; rfl
    have ea : (m.get (row r + 2) (by omega)).toNat = baseOf m r.toNat := by
      rw [Mem.get_eq, ha.2.2.1]; rfl
    have hs := (roomIn_spec (m := m) (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega)) t
      (by rw [el, ea]; exact hm) 1 (m.get (row r + 1) (by omega)) acc false
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ hc (n := 0) ⟨_, .top⟩).2 rfl (treeOf m r.toNat)
      (by rw [el, ea]; exact h.holds _ hr') (by rw [el]; omega)
    simp only [el, Nat.add_zero] at hs
    rw [rooms, dite_eq_left hr, ite_eq_left hc, ih (by rw [hs, e]; omega), hs, e]; omega
  | case2 r acc hr hr' ha hm hc ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hc' : ¬ t.toNat ≤ levelOf m r.toNat := by
      intro h'; refine hc ?_
      rw [UInt64.le_iff_toNat_le, Mem.get_eq, ha.2.1]; exact h'
    have hz : roomOf t.toNat (levelOf m r.toNat) (treeOf m r.toNat) = 0 :=
      roomOf_zero _ (h.holds _ hr').fits fun b hb => by
        rw [Bool.eq_false_iff]; intro hx; have := hasRegion_le _ hx; omega
    rw [roomFrom_step hr', hz] at hb ⊢
    rw [rooms, dite_eq_left hr, ite_eq_right hc, ih (by rw [e]; omega), e]; omega
  | case3 r acc hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [rooms, dite_eq_right hr, roomFrom_end (by omega)]; rfl

/-- The specification's room, counted in blocks. -/
theorem roomFrom_bytes {m : Mem} (h : Wf m) (t : Nat) :
    (stateOf m).roomBytes (t + minOf m) = roomFrom m t 0 * 2 ^ (t + minOf m) := by
  have key : ∀ rs : List Nat, (∀ r ∈ rs, r < count m) →
      bytes ((rs.map fun r => (rootOf m r, treeOf m r)).flatMap fun p =>
        p.2.regions (t + minOf m) p.1.offset p.1.order) =
      (rs.map fun s => roomOf t (levelOf m s) (treeOf m s)).sum * 2 ^ (t + minOf m) := by
    intro rs
    induction rs with
    | nil => intro _; simp
    | cons r rest ih =>
      intro hr
      rw [List.map_cons, List.flatMap_cons, bytes_append,
        ih fun s hs => hr s (List.mem_cons_of_mem _ hs), List.map_cons, List.sum_cons, Nat.add_mul]
      congr 1
      exact roomOf_bytes _ (h.holds r (hr r (List.mem_cons_self ..))).fits
  have := key (List.range (count m)) fun r hr => List.mem_range.mp hr
  unfold roomFrom
  rw [Nat.sub_zero, ← List.range_eq_range']
  exact this

end Cada.Core.BlockTree

namespace Cada.Core.BlockTree

theorem commit_answer (p : BlockTree) (kind off ord : UInt64) {q : Nat} (h0 : 0 < q) (h4 : q < 4) :
    (commit p kind off ord).mem.read q = p.mem.read q :=
  commit_other p kind off ord ⟨h0, fun r hr => by have := p.wf.after r hr; omega⟩

/-! ## The demands -/

theorem Demands.outside {m : Mem} {a n q : Nat} (h : Demands m a n) (hq : a ≤ q) : Outside m q :=
  ⟨by have := h.table; omega, fun r hr => .inr (by have := h.trees r hr; omega)⟩

end Cada.Core.BlockTree

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree)

/-! ## The free blocks of one level in one tree -/

/-- How many free blocks of level `t` a tree of level `l` has. -/
noncomputable def leavesOf (t l : Nat) : Tree → Nat
  | .free => if l = t then 1 else 0
  | .live => 0
  | .node u v => leavesOf t (l - 1) u + leavesOf t (l - 1) v

theorem leavesOf_le {t : Nat} (s : Tree) : ∀ {l : Nat}, s.WellFormed 0 l →
    leavesOf t l s ≤ 2 ^ l := by
  induction s with
  | free => intro l _; have := Nat.two_pow_pos l; unfold leavesOf; split <;> omega
  | live => intro l _; exact Nat.zero_le _
  | node u v hu hv =>
    intro l ⟨h0, h1, h2⟩
    have := hu h1; have := hv h2
    rw [Cada.two_pow_pred (o := l) (by omega)]
    simp only [leavesOf]; omega

theorem leavesOf_zero {t : Nat} (s : Tree) : ∀ {l : Nat}, hasFree l t s = false →
    leavesOf t l s = 0 := by
  induction s with
  | free => intro l h; simp [hasFree] at h; simp [leavesOf]; omega
  | live => intros; rfl
  | node u v hu hv =>
    intro l h
    simp only [hasFree, Bool.or_eq_false_iff] at h
    simp only [leavesOf, hu h.1, hv h.2]

/-- It is the number of free blocks of that order in the specification. -/
theorem leavesOf_count {t mn : Nat} (s : Tree) : ∀ {x l : Nat}, s.WellFormed 0 l →
    ((s.freeBlocks x (l + mn)).map (·.order)).count (t + mn) = leavesOf t l s := by
  induction s with
  | free =>
    intro x l _
    simp only [Tree.freeBlocks, List.map_cons, List.map_nil, leavesOf, List.count_cons,
      List.count_nil, beq_iff_eq]
    split <;> split <;> omega
  | live => intros; rfl
  | node u v hu hv =>
    intro x l ⟨h0, h1, h2⟩
    simp only [Tree.freeBlocks, List.map_append, List.count_append, leavesOf,
      show l + mn - 1 = l - 1 + mn by omega, hu h1, hv h2]

/-- What `leavesIn` still has to count. -/
abbrev LeavesLeft (m : Mem) (a l t : Nat) (j k n : Nat) : Prop :=
  ∃ y, Rest m a l 0 0 (fun k _ s => leavesOf t k s) (· + ·) 0 j k y n

theorem leavesIn_spec {m : Mem} (a l t : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64)
    (up : Bool) (hj : InTree j.toNat k.toNat l.toNat) (ht : t.toNat ≤ k.toNat) : ∀ {n : Nat},
    LeavesLeft m a.toNat l.toNat t.toNat j.toNat k.toNat n →
    (up = true → acc.toNat + n < 2 ^ 64 →
      (leavesIn m a l t h j k acc up hj).toNat = acc.toNat + n) ∧
    (up = false → ∀ s, Holds m a.toNat j.toNat k.toNat s →
      acc.toNat + leavesOf t.toNat k.toNat s + n < 2 ^ 64 →
      (leavesIn m a l t h j k acc up hj).toNat =
        acc.toNat + leavesOf t.toNat k.toNat s + n) := by
  induction j, k, acc, up, hj using leavesIn.induct (m := m) (a := a) (l := l) (t := t)
    (h := h) with
  | case1 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨v, n', hv, hr', rfl⟩ := hr.across hk ((toNat_even j).mp he)
    have e := (hj.across hk he).1
    rw [← e] at hv hr'
    rw [leavesIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_left he,
      (ih ht ⟨_, hr'⟩).2 rfl v hv (by omega)]
    omega
  | case2 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨y', hr'⟩ := hr.up hk (fun e => he ((toNat_even j).mpr e))
    rw [← hu.1, ← hu.2.1] at hr'
    rw [leavesIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_right he]
    exact (ih (by rw [hu.1]; omega) ⟨_, hr'⟩).1 rfl hb
  | case3 j k acc hj hk =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    have := hr.done (Nat.le_of_not_lt hk)
    rw [leavesIn, dite_eq_left rfl, dite_eq_right hk, this]; rfl
  | case4 j k acc up hj hup w hf hk hk' ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have htk : t.toNat < k.toNat := hk
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hf' := hf
    rw [test_eq (by omega)] at hf'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ (Nat.le_trans ht hl)).1] at hf'
    cases s with
    | free => simp [hasFree] at hf'; omega
    | live => simp [hasFree] at hf'
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      simp only [leavesOf] at hb ⊢
      have ek : k.toNat - 1 + 1 = k.toNat := by omega
      rw [← ek] at hr
      have hl' := hr.lower (k := k.toNat - 1) hv
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hl'
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hu
      have := (ih (by rw [pred_toNat hk']; omega) ⟨_, hl'⟩).2 rfl u hu
        (by rw [pred_toNat hk']; omega)
      rw [leavesIn, dite_eq_right hup]
      refine (dite_eq_left hf).symm ▸ (dite_eq_left hk).symm ▸ this.trans ?_
      rw [pred_toNat hk']; omega
  | case5 j k acc up hj hup w hf hk ih =>
    intro n hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hf' := hf
    rw [test_eq (by omega)] at hf'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ (Nat.le_trans ht hl)).1] at hf'
    have hkt : k.toNat = t.toNat := Nat.le_antisymm (Nat.le_of_not_lt hk) ht
    cases s with
    | live => simp [hasFree] at hf'
    | node u v =>
      exfalso
      have h0 := hm.fits.1
      simp only [hasFree, Bool.or_eq_true] at hf'
      rcases hf' with h | h <;> (have := hasFree_le _ h; omega)
    | free =>
      have e1 : leavesOf t.toNat k.toNat .free = 1 := by simp [leavesOf, hkt]
      rw [e1] at hb ⊢
      have e2 : (acc + 1).toNat = acc.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      rw [leavesIn, dite_eq_right hup]
      exact (dite_eq_left hf).symm ▸ (dite_eq_right hk).symm ▸
        ((ih ht hr).1 rfl (by rw [e2]; exact hb)).trans (by rw [e2])
  | case6 j k acc up hj hup w hf ih =>
    intro n hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hf' := hf
    rw [test_eq (by omega)] at hf'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ (Nat.le_trans ht hl)).1, Bool.not_eq_true] at hf'
    rw [leavesOf_zero s hf'] at hb ⊢
    rw [leavesIn, dite_eq_right hup]
    exact (dite_eq_right hf).symm ▸ (ih ht hr).1 rfl hb

/-! ## The divided blocks of one tree -/

/-- What `nodesIn` still has to count. -/
abbrev NodesLeft (m : Mem) (a l : Nat) (j k n : Nat) : Prop :=
  ∃ y, Rest m a l 0 0 (fun _ _ s => s.nodes) (· + ·) 0 j k y n

theorem nodesIn_spec {m : Mem} (a l : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64)
    (up : Bool) (hj : InTree j.toNat k.toNat l.toNat) : ∀ {n : Nat},
    NodesLeft m a.toNat l.toNat j.toNat k.toNat n →
    (up = true → acc.toNat + n < 2 ^ 64 → (nodesIn m a l h j k acc up hj).toNat = acc.toNat + n) ∧
    (up = false → ∀ s, Holds m a.toNat j.toNat k.toNat s → acc.toNat + s.nodes + n < 2 ^ 64 →
      (nodesIn m a l h j k acc up hj).toNat = acc.toNat + s.nodes + n) := by
  induction j, k, acc, up, hj using nodesIn.induct (m := m) (a := a) (l := l) (h := h) with
  | case1 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨v, n', hv, hr', rfl⟩ := hr.across hk ((toNat_even j).mp he)
    have e := (hj.across hk he).1
    rw [← e] at hv hr'
    rw [nodesIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_left he,
      (ih ⟨_, hr'⟩).2 rfl v hv (by omega)]
    omega
  | case2 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨y', hr'⟩ := hr.up hk (fun e => he ((toNat_even j).mpr e))
    rw [← hu.1, ← hu.2.1] at hr'
    rw [nodesIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_right he]
    exact (ih ⟨_, hr'⟩).1 rfl hb
  | case3 j k acc hj hk =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    have := hr.done (Nat.le_of_not_lt hk)
    rw [nodesIn, dite_eq_left rfl, dite_eq_right hk, this]; rfl
  | case4 j k acc up hj hup w hk hk' ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have ht := hk.2
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl] at ht
    cases s with
    | free => simp [treeTag] at ht
    | live => simp [treeTag] at ht
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      simp only [Tree.nodes] at hb ⊢
      have ek : k.toNat - 1 + 1 = k.toNat := by omega
      rw [← ek] at hr
      have hl' := hr.lower (k := k.toNat - 1) hv
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hl'
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hu
      have e2 : (acc + 1).toNat = acc.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have := (ih ⟨_, hl'⟩).2 rfl u hu (by rw [e2]; omega)
      rw [nodesIn, dite_eq_right hup]
      refine (dite_eq_left hk).symm ▸ this.trans ?_
      rw [e2]; omega
  | case5 j k acc up hj hup w hk ih =>
    intro n hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hz : s.nodes = 0 := by
      cases s with
      | free | live => rfl
      | node u v =>
        refine absurd ⟨show 0 < k.toNat from hm.2.1, ?_⟩ hk
        simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl]; rfl
    rw [hz] at hb ⊢
    rw [nodesIn, dite_eq_right hup]
    exact (dite_eq_right hk).symm ▸ (ih hr).1 rfl hb

/-! ## All trees -/

/-- A sum over the roots from `r` on. -/
noncomputable def overRoots (m : Mem) (f : Nat → Nat) (r : Nat) : Nat :=
  ((List.range' r (count m - r)).map f).sum

theorem overRoots_step {m : Mem} {f : Nat → Nat} {r : Nat} (h : r < count m) :
    overRoots m f r = f r + overRoots m f (r + 1) := by
  unfold overRoots
  rw [show count m - r = count m - (r + 1) + 1 by omega, List.range'_succ, List.map_cons,
    List.sum_cons]

theorem overRoots_end {m : Mem} {f : Nat → Nat} {r : Nat} (h : count m ≤ r) :
    overRoots m f r = 0 := by
  unfold overRoots; rw [show count m - r = 0 by omega]; rfl

theorem overRoots_le {m : Mem} {f : Nat → Nat} (h : ∀ r < count m, f r ≤ 2 ^ 30) :
    ∀ (d r : Nat), count m - r = d → overRoots m f r ≤ d * 2 ^ 30 := by
  intro d
  induction d with
  | zero => intro r hd; rw [overRoots_end (by omega)]; exact Nat.zero_le _
  | succ d ih =>
    intro r hd
    have := ih (r + 1) (by omega)
    have := h r (by omega)
    rw [overRoots_step (by omega), Nat.succ_mul]; omega

/-- The free blocks of level `t` in the roots from `r` on. -/
noncomputable def leavesFrom (m : Mem) (t r : Nat) : Nat :=
  overRoots m (fun s => leavesOf t (levelOf m s) (treeOf m s)) r

theorem leavesFrom_step {m : Mem} {t r : Nat} (h : r < count m) :
    leavesFrom m t r = leavesOf t (levelOf m r) (treeOf m r) + leavesFrom m t (r + 1) :=
  overRoots_step h

theorem leavesFrom_le {m : Mem} (h : Wf m) (t : Nat) : leavesFrom m t 0 ≤ 2 ^ 46 := by
  have := overRoots_le (m := m) (f := fun s => leavesOf t (levelOf m s) (treeOf m s))
    (fun r hr => Nat.le_trans (leavesOf_le _ (h.holds r hr).fits)
      (Nat.pow_le_pow_right (by decide) (h.room r hr).level)) _ 0 rfl
  have := h.few
  unfold leavesFrom; omega

theorem leaves_spec {m : Mem} (h : Wf m) (t r acc : UInt64)
    (hb : acc.toNat + leavesFrom m t.toNat r.toNat < 2 ^ 64) :
    (leaves m h t r acc).toNat = acc.toNat + leavesFrom m t.toNat r.toNat := by
  induction r, acc using leaves.induct (m := m) (h := h) (t := t) with
  | case1 r acc hr hr' ha hm hc ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [leavesFrom_step hr'] at hb ⊢
    have el : (m.get (row r + 1) (by omega)).toNat = levelOf m r.toNat := by
      rw [Mem.get_eq, ha.2.1]; rfl
    have ea : (m.get (row r + 2) (by omega)).toNat = baseOf m r.toNat := by
      rw [Mem.get_eq, ha.2.2.1]; rfl
    have hs := (leavesIn_spec (m := m) (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega))
      t (by rw [el, ea]; exact hm) 1 (m.get (row r + 1) (by omega)) acc false
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ hc (n := 0) ⟨_, .top⟩).2 rfl (treeOf m r.toNat)
      (by rw [el, ea]; exact h.holds _ hr') (by rw [el]; omega)
    simp only [el, Nat.add_zero] at hs
    rw [leaves, dite_eq_left hr, ite_eq_left hc, ih (by rw [hs, e]; omega), hs, e]; omega
  | case2 r acc hr hr' ha hm hc ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hc' : ¬ t.toNat ≤ levelOf m r.toNat := by
      intro h'; refine hc ?_
      rw [UInt64.le_iff_toNat_le, Mem.get_eq, ha.2.1]; exact h'
    have hz : leavesOf t.toNat (levelOf m r.toNat) (treeOf m r.toNat) = 0 :=
      leavesOf_zero _ (by rw [Bool.eq_false_iff]; intro hx; have := hasFree_le _ hx; omega)
    rw [leavesFrom_step hr', hz] at hb ⊢
    rw [leaves, dite_eq_left hr, ite_eq_right hc, ih (by rw [e]; omega), e]; omega
  | case3 r acc hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [leaves, dite_eq_right hr, leavesFrom, overRoots_end (by omega)]; rfl

theorem dividedFrom_spec {m : Mem} (h : Wf m) (r acc : UInt64)
    (hb : acc.toNat + overRoots m (fun s => (treeOf m s).nodes) r.toNat < 2 ^ 64) :
    (dividedFrom m h r acc).toNat =
      acc.toNat + overRoots m (fun s => (treeOf m s).nodes) r.toNat := by
  induction r, acc using dividedFrom.induct (m := m) (h := h) with
  | case1 r acc hr hr' ha hm ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [overRoots_step hr'] at hb ⊢
    have el : (m.get (row r + 1) (by omega)).toNat = levelOf m r.toNat := by
      rw [Mem.get_eq, ha.2.1]; rfl
    have ea : (m.get (row r + 2) (by omega)).toNat = baseOf m r.toNat := by
      rw [Mem.get_eq, ha.2.2.1]; rfl
    have hs := (nodesIn_spec (m := m) (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega))
      (by rw [el, ea]; exact hm) 1 (m.get (row r + 1) (by omega)) acc false
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ (n := 0) ⟨_, .top⟩).2 rfl (treeOf m r.toNat)
      (by rw [el, ea]; exact h.holds _ hr') (by omega)
    simp only [Nat.add_zero] at hs
    rw [dividedFrom, dite_eq_left hr, ih (by rw [hs, e]; omega), hs, e]; omega
  | case2 r acc hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [dividedFrom, dite_eq_right hr, overRoots_end (by omega)]; rfl

/-! ## The most that can be divided -/

theorem mostFrom_spec {m : Mem} (h : Wf m) (r acc : UInt64)
    (hb : acc.toNat + overRoots m (fun s => 2 ^ levelOf m s - 1) r.toNat < 2 ^ 64) :
    (mostFrom m h r acc).toNat =
      acc.toNat + overRoots m (fun s => 2 ^ levelOf m s - 1) r.toNat := by
  induction r, acc using mostFrom.induct (m := m) (h := h) with
  | case1 r acc hr ha ih =>
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [overRoots_step hr'] at hb ⊢
    have el : (m.get (row r + 1) (by omega)).toNat = levelOf m r.toNat := by
      rw [Mem.get_eq, ha.2.1]; rfl
    have hl := (h.room _ hr').level
    have hp := Nat.two_pow_pos (levelOf m r.toNat)
    have es : (single (m.get (row r + 1) (by omega)) - 1).toNat =
        2 ^ levelOf m r.toNat - 1 := by
      rw [toNat_single_sub_one (by omega), el]
    have ea : (acc + (single (m.get (row r + 1) (by omega)) - 1)).toNat =
        acc.toNat + (2 ^ levelOf m r.toNat - 1) := by
      rw [UInt64.toNat_add, es]; omega
    rw [mostFrom, dite_eq_left hr, ih (by rw [ea, e]; omega), ea, e]; omega
  | case2 r acc hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [mostFrom, dite_eq_right hr, overRoots_end (by omega)]; rfl

/-! ## The splits a list needs -/

theorem toNat_shortage (n s f : UInt64) :
    (shortage n s f).toNat = (n.toNat + s.toNat - f.toNat + 1) / 2 := by
  have half : ∀ x y : UInt64, ((x >>> (1 : UInt64)) + (y >>> (1 : UInt64)) +
      ((x ||| y) &&& 1)).toNat = (x.toNat + y.toNat + 1) / 2 := by
    intro x y
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have e1 : ∀ z : UInt64, (z >>> (1 : UInt64)).toNat = z.toNat / 2 := fun z => by
      simp [Nat.shiftRight_eq_div_pow]
    have e2 : ((x ||| y) &&& 1).toNat = if x.toNat % 2 = 1 ∨ y.toNat % 2 = 1 then 1 else 0 := by
      rw [UInt64.toNat_and, UInt64.toNat_or, show (1 : UInt64).toNat = 1 from rfl,
        Nat.and_one_is_mod]
      by_cases h : x.toNat % 2 = 1 ∨ y.toNat % 2 = 1
      · rw [ite_eq_left h]; exact Nat.or_mod_two_eq_one.mpr h
      · rw [ite_eq_right h]
        have := mt Nat.or_mod_two_eq_one.mp h; omega
    rw [UInt64.toNat_add, UInt64.toNat_add, e1, e1, e2]
    split <;> omega
  unfold shortage
  simp only
  rw [half]
  by_cases h : f ≤ n
  · have h' : f.toNat ≤ n.toNat := h
    rw [ite_eq_left h, ite_eq_left h, toNat_sub h]; omega
  · have h' : ¬ f.toNat ≤ n.toNat := h
    have e := toNat_sub (a := f) (b := n) (by show n.toNat ≤ f.toNat; omega)
    rw [ite_eq_right h, ite_eq_right h]
    by_cases h2 : f - n ≤ s
    · have h3 : (f - n).toNat ≤ s.toNat := h2
      rw [ite_eq_left h2, toNat_sub h2, e]; simp only [UInt64.toNat_zero]; omega
    · have h3 : ¬ (f - n).toNat ≤ s.toNat := h2
      rw [ite_eq_right h2]; simp only [UInt64.toNat_zero]; omega

end Cada.Core.BlockTree
