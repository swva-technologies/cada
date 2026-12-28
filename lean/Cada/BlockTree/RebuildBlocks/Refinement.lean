-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Rebuild.Refinement
import Cada.BlockTree.RebuildBlocks.Impl
import Cada.BlockTree.RebuildBlocks.Spec

/-!
# A tree from all its blocks: the core does what the specification says

`rebuildBlocks_eq`: on a tree that has just started, the core accepts a list of blocks exactly
when the specification's `fromAllBlocks` does, leaves the same tree, and refuses for the same
reason.
-/

namespace Cada.BlockTree

/-- Steps leave the roots as they are. -/
theorem steps_keep {steps : List Step} : ∀ {s s' : State}, s.Invariant →
    steps.foldlM commit s = .ok s' → s'.Invariant ∧ s'.config = s.config := by
  induction steps with
  | nil => intro s s' hs h; cases h; exact ⟨hs, rfl⟩
  | cons step rest ih =>
    intro s s' hs h
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    next s1 h1 =>
      obtain ⟨i1, i2⟩ := commit_spec hs h1
      obtain ⟨j1, j2⟩ := ih i1 h
      exact ⟨j1, j2.trans i2.1⟩

/-- `takeBlock` leaves a tree over the same roots. -/
theorem takeBlock_keeps {s s' : State} (hs : s.Invariant) {b : Block}
    (h : takeBlock s b = .ok s') : s'.Invariant ∧ s'.config = s.config := by
  unfold takeBlock at h
  split at h
  next s1 h1 => cases h; exact ⟨(commit_spec hs h1).1, (commit_spec hs h1).2.1⟩
  next =>
    split at h
    · exact steps_keep hs h
    · cases h

/-- So does `takeOrder`. -/
theorem takeOrder_keeps {k : Nat} : ∀ {list : List Leaf} {s s' : State}, s.Invariant →
    takeOrder s k list = .ok s' → s'.Invariant ∧ s'.config = s.config := by
  intro list
  induction list with
  | nil => intro s s' hs h; cases h; exact ⟨hs, rfl⟩
  | cons l rest ih =>
    intro s s' hs h
    unfold takeOrder at h
    split at h
    · split at h
      next s1 h1 =>
        obtain ⟨i1, i2⟩ := takeBlock_keeps hs h1
        obtain ⟨j1, j2⟩ := ih i1 h
        exact ⟨j1, j2.trans i2⟩
      next => cases h
    · exact ih hs h

/-- So does `takeOrders`. -/
theorem takeOrders_keeps {list : List Leaf} (k : Nat) : ∀ {s s' : State}, s.Invariant →
    takeOrders s list k = .ok s' → s'.Invariant ∧ s'.config = s.config := by
  induction k with
  | zero => intro s s' hs h; exact takeOrder_keeps hs h
  | succ k ih =>
    intro s s' hs h
    unfold takeOrders at h
    split at h
    next => cases h
    next s1 h1 =>
      obtain ⟨i1, i2⟩ := takeOrder_keeps hs h1
      split at h
      · obtain ⟨j1, j2⟩ := ih i1 h; exact ⟨j1, j2.trans i2⟩
      · cases h; exact ⟨i1, i2⟩

end Cada.BlockTree

namespace Cada.Core.BlockTree

open Cada.BlockTree (State Leaf Unfit fromAllBlocks)

/-- The core checks the orders of the list as `fromAllBlocks` does. -/
theorem ordersFit_eq (n : UInt64) (c : Leaves n) (min top i : UInt64) :
    ordersFit n c min top i = (listedFrom c.mem n.toNat i.toNat).all fun l =>
      min.toNat ≤ l.block.order ∧ l.block.order ≤ top.toNat := by
  induction i using ordersFit.induct (n := n) (c := c) (min := min) (top := top) with
  | case1 i h ha ord hlt | case2 i h ha ord hlt hgt | case3 i h ha ord hlt hgt ih =>
    rw [ordersFit, dite_eq_left h, listedFrom_step (show i.toNat < n.toNat from h)]
    have e : ord.toNat = (c.mem.read (2 * i.toNat + 1)).toNat / 2 := by
      simp only [ord, Mem.get_eq, ha.2.1]; exact (shape_eq _).1
    first
      | simp only [UInt64.lt_iff_toNat_lt, e] at hlt hgt
      | simp only [UInt64.lt_iff_toNat_lt, e] at hlt
    simp only [UInt64.lt_iff_toNat_lt, Mem.get_eq, ha.2.1, (shape_eq _).1, List.all_cons, leafOf]
    first
      | (rw [ite_eq_left hlt]; simp; omega)
      | (rw [ite_eq_right hlt, ite_eq_left hgt]; simp; omega)
      | (rw [ite_eq_right hlt, ite_eq_right hgt, ih, ha.2.2.2]; simp; omega)
  | case4 i h =>
    have h' : ¬ i.toNat < n.toNat := h
    rw [ordersFit, dite_eq_right h, listedFrom_end (by omega)]; rfl

/-- What the core says after a call of the specification that may refuse. -/
def Did {ε : Type} (q : BlockTree) : Except ε State → Prop
  | .ok s => q.mem.read 0 = 0 ∧ q.state = s
  | .error _ => q.mem.read 0 ≠ 0

/-- The core takes one block as the specification does. -/
theorem takeBlock_eq (p : BlockTree) (off ord top : UInt64) (ht : top.toNat < 64)
    (hc : p.state.config.maxOrder = top.toNat) :
    Did (takeBlock p off ord top) (Cada.BlockTree.takeBlock p.state ⟨off.toNat, ord.toNat⟩) := by
  have h1 := commit_result p 0 off ord
  unfold takeBlock Cada.BlockTree.takeBlock
  simp only [stepOf, ite_true, Mem.get_eq, UInt64.toNat_zero] at h1 ⊢
  rw [hc]
  split at h1
  next s e => rw [e, ite_eq_left h1.1]; exact h1
  next r e =>
    rw [e, ite_eq_right h1.1]
    simp only
    by_cases hlt : ord < top
    case neg => rw [ite_eq_right hlt, ite_eq_right (show ¬ ord.toNat < top.toNat from hlt)]; exact h1.1
    have hlt' : ord.toNat < top.toNat := hlt
    rw [ite_eq_left hlt, ite_eq_left hlt']
    have ek : (ord + 1).toNat = ord.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hk : (ord + 1).toNat < 64 := by omega
    have ea : (⟨((off >>> (ord + 1)) <<< (ord + 1)).toNat, (ord + 1).toNat⟩ : Block) =
        Block.above ⟨off.toNat, ord.toNat⟩ (ord.toNat + 1) := by
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk, toNat_shr hk, Nat.shiftLeft_eq, ek]
      unfold Block.above
      congr 1
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) off.toNat_lt)
    generalize (off >>> (ord + 1)) <<< (ord + 1) = a at ea ⊢
    generalize commit p 0 off ord = q at h1 ⊢
    have h2 := commit_result q 3 a (ord + 1)
    simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind, ← h1.2]
    simp only [stepOf, ea, show ¬ (3 : UInt64) = 0 by decide, show ¬ (3 : UInt64) = 1 by decide,
      show ¬ (3 : UInt64) = 2 by decide, ite_false] at h2
    split at h2
    case h_2 r' e' => rw [e', ite_eq_right h2.1]; exact h2.1
    case h_1 s1 e' =>
    rw [e', ite_eq_left h2.1]
    simp only
    generalize commit q 3 a (ord + 1) = q1 at h2 ⊢
    have h3 := commit_result q1 1 a (ord + 1)
    simp only [stepOf, ea, show ¬ (1 : UInt64) = 0 by decide, ite_true, ite_false] at h3
    rw [← h2.2]
    split at h3
    case h_2 r' e' => rw [e', ite_eq_right h3.1]; exact h3.1
    case h_1 s2 e' =>
    rw [e', ite_eq_left h3.1]
    simp only
    generalize commit q1 1 a (ord + 1) = q2 at h3 ⊢
    have h4 := commit_result q2 0 off ord
    simp only [stepOf, ite_true] at h4
    rw [← h3.2]
    split at h4
    case h_2 r' e' => rw [e']; exact h4.1
    case h_1 s3 e' => rw [e']; exact h4

/-- The core takes the blocks of one order as the specification does. -/
theorem takeOrder_eq (n : UInt64) (c : Leaves n) (top k : UInt64) (ht : top.toNat < 64)
    (p : BlockTree) (i : UInt64) (hc : p.state.config.maxOrder = top.toNat) :
    Rebuilt (takeOrder n c top k p i)
      (Cada.BlockTree.takeOrder p.state k.toNat (listedFrom c.mem n.toNat i.toNat)) := by
  induction p, i using takeOrder.induct (n := n) (c := c) (top := top) (k := k) with
  | case1 p i h ha ord hk q hs hq ih | case2 p i h ha ord hk q hs hq =>
    have hr := takeBlock_eq p (c.mem.get (i + i) (by omega)) ord top ht hc
    have hq0 : q.mem.read 0 = 0 ↔ q.mem.get 0 (by simp; omega) = 0 := by simp
    have hkeep := fun s' => Cada.BlockTree.takeBlock_keeps (s' := s')
      (show p.state.Invariant from p.wf.invariant)
      (b := ⟨(c.mem.get (i + i) (by omega)).toNat, ord.toNat⟩)
    rw [takeOrder, dite_eq_left h]
    simp only
    rw [ite_eq_left hk, listedFrom_step (show i.toNat < n.toNat from h)]
    unfold Cada.BlockTree.takeOrder
    have el : (leafOf (c.mem.read (2 * i.toNat)) (c.mem.read (2 * i.toNat + 1))).block =
        ⟨(c.mem.get (i + i) (by omega)).toNat, ord.toNat⟩ := by
      simp [leafOf, ord, Mem.get_eq, ha.1, ha.2.1, (shape_eq _).1]
    rw [el, ite_eq_left (congrArg UInt64.toNat hk)]
    cases e : Cada.BlockTree.takeBlock p.state
      ⟨(c.mem.get (i + i) (by omega)).toNat, ord.toNat⟩ with
    | ok s' =>
      rw [e] at hr
      first
        | (rw [ite_eq_left hq, ← hr.2, ← ha.2.2.2]
           refine ih ?_
           rw [show q.state = s' from hr.2, (hkeep _ e).2, hc])
        | exact absurd (hq0.mp hr.1) hq
    | error r =>
      rw [e] at hr
      first
        | exact absurd (hq0.mpr hq) hr
        | (rw [ite_eq_right hq]; exact read_status hs 4)
  | case3 p i h ha ord hk ih =>
    rw [takeOrder, dite_eq_left h]
    simp only
    rw [ite_eq_right hk, listedFrom_step (show i.toNat < n.toNat from h)]
    unfold Cada.BlockTree.takeOrder
    have el : (leafOf (c.mem.read (2 * i.toNat)) (c.mem.read (2 * i.toNat + 1))).block.order =
        ord.toNat := by
      simp [leafOf, ord, Mem.get_eq, ha.2.1, (shape_eq _).1]
    rw [el, ite_eq_right (fun e => hk (UInt64.toNat_inj.mp e)), ← ha.2.2.2]
    exact ih hc
  | case4 p i h =>
    have h' : ¬ i.toNat < n.toNat := h
    rw [takeOrder, dite_eq_right h, listedFrom_end (by omega)]
    have hm : 4 ≤ p.mem.size := by have := p.wf.table; omega
    exact ⟨read_status hm 0, (p.wf.quiet (status_quiet hm 0)).2⟩

/-- The list from its first block on is the whole list. -/
theorem listedFrom_zero (m : Mem) (n : Nat) : listedFrom m n (0 : UInt64).toNat = listed m n := by
  simp [listedFrom, listed, List.range_eq_range']

/-- The core takes the blocks of every order as the specification does. -/
theorem takeOrders_eq (n : UInt64) (c : Leaves n) (min top k : UInt64) (ht : top.toNat < 64)
    (p : BlockTree) (hc : p.state.config.maxOrder = top.toNat)
    (hm : p.state.minOrder = min.toNat) :
    Rebuilt (takeOrders n c min top k p)
      (Cada.BlockTree.takeOrders p.state (listed c.mem n.toNat) k.toNat) := by
  induction k, p using takeOrders.induct (n := n) (c := c) (min := min) (top := top) with
  | case1 k p q hq hlt ih | case2 k p q hq hlt | case3 k p q hq =>
    have hr := takeOrder_eq n c top k ht p 0 hc
    rw [listedFrom_zero] at hr
    have hkeep := fun s' => Cada.BlockTree.takeOrder_keeps (k := k.toNat) (s' := s')
      (list := listed c.mem n.toNat) (show p.state.Invariant from p.wf.invariant)
    have hq0 : q.mem.read 0 = 0 ↔ q.mem.get 0 (by have := q.wf.table; simp; omega) = 0 := by simp
    have es : Cada.BlockTree.takeOrders p.state (listed c.mem n.toNat) k.toNat =
        match Cada.BlockTree.takeOrder p.state k.toNat (listed c.mem n.toNat) with
        | .error e => .error e
        | .ok s' => if p.state.minOrder < k.toNat then
            Cada.BlockTree.takeOrders s' (listed c.mem n.toNat) (k.toNat - 1) else .ok s' := by
      cases k.toNat with
      | zero =>
        unfold Cada.BlockTree.takeOrders
        split <;> simp_all
      | succ j => conv => lhs; unfold Cada.BlockTree.takeOrders
                  rfl
    rw [es, takeOrders]
    simp only
    cases e : Cada.BlockTree.takeOrder p.state k.toNat (listed c.mem n.toNat) with
    | error r =>
      rw [e] at hr
      have hne : q.mem.read 0 ≠ 0 := by
        cases r <;> rw [show q.mem.read 0 = _ from hr] <;> decide
      first
        | exact absurd (hq0.mpr hq) hne
        | (rw [ite_eq_right hq]; exact hr)
    | ok s' =>
      rw [e] at hr
      have hr2 : q.state = s' := hr.2
      first
        | (rw [ite_eq_left hq, ite_eq_left hlt]
           have hlt' : min.toNat < k.toNat := hlt
           simp only
           rw [ite_eq_left (hm ▸ hlt'), ← hr2, ← pred_toNat (by omega)]
           have hk := (hkeep _ e).2
           exact ih (by rw [hr2, hk, hc])
             (by rw [hr2, ← hm]; exact congrArg Cada.BlockTree.Config.minOrder hk))
        | (rw [ite_eq_left hq, ite_eq_right hlt]
           have hlt' : ¬ min.toNat < k.toNat := hlt
           simp only
           rw [ite_eq_right (hm ▸ hlt')]
           exact hr)
        | exact absurd (hq0.mp hr.1) hq

/-- The core ends as the specification does: with a gap, or with the free blocks given back. -/
theorem finish_eq (n : UInt64) (c : Leaves n) (p : BlockTree) :
    Rebuilt (finish n c (p.mem.read 4) p)
      (if p.state.free = [] then .ok (Cada.BlockTree.freeLeaves p.state (listed c.mem n.toNat))
        else .error .gap) := by
  have hp := plan_finds p
  unfold finish
  simp only [Mem.get_eq, UInt64.toNat_zero] at hp ⊢
  by_cases hr : (plan p (p.mem.read 4)).mem.read 0 = 0
  · rw [ite_eq_left hr, ite_eq_right (hp.1.mp hr)]
    exact read_status (by have := (plan p (p.mem.read 4)).wf.table; omega) 7
  · rw [ite_eq_right hr, ite_eq_left (Decidable.byContradiction fun hf => hr (hp.1.mpr hf))]
    have hf := freeFrom_eq n c (plan p (p.mem.read 4)) 0
    rw [hp.2, listedFrom_zero] at hf
    exact hf

/-- **On a tree that has just started the core does what `fromAllBlocks` says:** it accepts the
same lists of blocks, leaves the same tree, and refuses for the same reason. -/
theorem rebuildBlocks_eq (n : UInt64) (c : Leaves n) (p : BlockTree)
    {cfg : Cada.BlockTree.Config} (hp : Cada.BlockTree.start cfg = .ok p.state) :
    Rebuilt (rebuildBlocks n c p) (fromAllBlocks cfg (listed c.mem n.toNat)) := by
  obtain ⟨h1, h2⟩ := maxOrder_eq p
  have hcfg : p.state.config = cfg := (Cada.BlockTree.start_spec hp).2.1
  have hmin : (p.mem.read 4).toNat = p.state.config.minOrder := rfl
  have h := takeOrders_eq n c (p.mem.read 4) _ (topFrom p.mem p.wf 0 0) h1 p h2.symm hmin.symm
  have hfit := ordersFit_eq n c (p.mem.read 4) (topFrom p.mem p.wf 0 0) 0
  rw [listedFrom_zero, h2, hmin] at hfit
  subst hcfg
  unfold rebuildBlocks fromAllBlocks
  rw [hp]
  simp only [Mem.get_eq, UInt64.reduceToNat]
  by_cases hf : ordersFit n c (p.mem.read 4) (topFrom p.mem p.wf 0 0) 0 = true
  case neg =>
    rw [ite_eq_right hf, ite_eq_right (fun h => hf (hfit.trans h))]
    exact read_status (by have := p.wf.table; omega) 4
  case pos =>
  rw [ite_eq_left hf, ite_eq_left (hfit.symm.trans hf)]
  rw [h2] at h
  generalize takeOrders n c (p.mem.read 4) (topFrom p.mem p.wf 0 0) (topFrom p.mem p.wf 0 0) p =
    q at h ⊢
  cases e : Cada.BlockTree.takeOrders p.state (listed c.mem n.toNat) p.state.config.maxOrder with
  | error r =>
    rw [e] at h
    have hne : q.mem.read 0 ≠ 0 := by
      cases r <;> rw [show q.mem.read 0 = _ from h] <;> decide
    rw [ite_eq_right hne]
    exact h
  | ok s =>
    rw [e] at h
    rw [ite_eq_left h.1]
    have hk := (Cada.BlockTree.takeOrders_keeps _ p.wf.invariant e).2
    rw [← h.2] at hk
    have hm : p.mem.read 4 = q.mem.read 4 :=
      UInt64.toNat_inj.mp (congrArg Cada.BlockTree.Config.minOrder hk).symm
    rw [hm, ← h.2]
    exact finish_eq n c q

end Cada.Core.BlockTree
