-- SPDX-License-Identifier: MIT
import Cada.Pool.Impl.State
import Cada.Pool.Spec

/-!
# Slot pool: giving everything back

`releaseAll` passes over the slots once and gives back each that is held, as
`cada_pool_release_handle` gives back one. The generations go on, so this is how a
pool starts again without reviving old handles.
-/

namespace Cada.Core.Pool

theorem toNat_odd (w : UInt64) : w &&& 1 ≠ 0 ↔ w.toNat % 2 = 1 := by
  rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
  show ¬ w.toNat &&& 1 = 0 ↔ _
  rw [Nat.and_one_is_mod]; omega

/-- Gives back the held slots from `i` on. The pool has `c`. -/
def endFrom (p : Pool) (c i : UInt64) (hc : c.toNat = cap p.mem) : Pool :=
  if h : i < c then
    have hi : i.toNat < cap p.mem := by rw [← hc]; exact h
    have ha := p.wf.slot_addr hi
    if h1 : p.mem.get (22 + i) (by omega) &&& 1 ≠ 0 then
      have r := giveBack_spec p.wf i hi (by
        have := (toNat_odd _).mp h1; rwa [Mem.get_eq, ha.1] at this)
      endFrom ⟨giveBack p.mem p.wf i hi, r.wf⟩ c (i + 1) (by
        rw [hc]; unfold cap; rw [r.frame 2 (.inl (by omega))])
    else endFrom p c (i + 1) hc
  else p
termination_by c.toNat - i.toNat
decreasing_by
  all_goals
    have := c.toNat_lt
    rw [UInt64.toNat_add]; simp; omega

/-- Gives back every held slot. It is never refused. -/
@[export cada_pool_release_all]
def releaseAll (p : Pool) : Pool :=
  have hs := p.wf.index.size_gt
  let c := p.mem.get 2 (by simp; omega)
  (endFrom p c 0 (by simp [c, cap])).status 0

end Cada.Core.Pool
