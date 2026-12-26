-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Impl.Fits

/-!
# Block tree: what dividing costs

`splitsAll` says how many blocks must be divided to take a list of blocks. From the
smallest order up, it compares what is needed with the free blocks of that order. What is
missing must come from dividing half as many blocks of the next order. It counts the free
blocks of an order only when some are needed.

`dividedAll` counts the blocks that are divided now, and `mostDividedAll` the most that
can ever be.

The core only reads: it changes neither the tree nor the answer words.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree)

/-! ## The free blocks of one level in one tree -/

/-- Counts the free blocks of level `t` from node `j` on, and `acc`. If `up`, node `j` is
counted already. -/
def leavesIn (m : Mem) (a l t : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64) (up : Bool)
    (hj : InTree j.toNat k.toNat l.toNat) : UInt64 :=
  if hup : up = true then
    if hk : k < l then
      have hu := hj.up hk
      if he : j &&& 1 = 0 then leavesIn m a l t h (j + 1) k acc false (hj.across hk he).2
      else leavesIn m a l t h (j >>> (1 : UInt64)) (k + 1) acc true
        (by rw [hu.1, hu.2.1]; exact hu.2.2)
    else acc
  else
    let w := m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)
    if hf : test w t = true then
      if hk : t < k then
        have hk' : 0 < k.toNat := by have : t.toNat < k.toNat := hk; omega
        leavesIn m a l t h (j + j) (k - 1) acc false (hj.halves' h.level hk').1
      else leavesIn m a l t h j k (acc + 1) true hj
    else leavesIn m a l t h j k acc true hj
termination_by walkLeft l.toNat j.toNat k.toNat up
decreasing_by
  · subst hup
    rw [(hj.across hk he).1]; exact walkLeft_across hk
  · subst hup
    rw [hu.1, hu.2.1]
    exact walkLeft_up hk (fun e => he ((toNat_even j).mpr e))
  · rw [Bool.not_eq_true] at hup; subst hup
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    rw [(toNat_double hp).1, pred_toNat hk']; exact walkLeft_down hk'
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj

/-! ## The divided blocks of one tree -/

/-- Counts the divided blocks from node `j` on, and `acc`. If `up`, node `j` is counted
already. -/
def nodesIn (m : Mem) (a l : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64) (up : Bool)
    (hj : InTree j.toNat k.toNat l.toNat) : UInt64 :=
  if hup : up = true then
    if hk : k < l then
      have hu := hj.up hk
      if he : j &&& 1 = 0 then nodesIn m a l h (j + 1) k acc false (hj.across hk he).2
      else nodesIn m a l h (j >>> (1 : UInt64)) (k + 1) acc true
        (by rw [hu.1, hu.2.1]; exact hu.2.2)
    else acc
  else
    let w := m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)
    if hk : 0 < k ∧ tag w = 3 then
      have hk' : 0 < k.toNat := hk.1
      nodesIn m a l h (j + j) (k - 1) (acc + 1) false (hj.halves' h.level hk').1
    else nodesIn m a l h j k acc true hj
termination_by walkLeft l.toNat j.toNat k.toNat up
decreasing_by
  · subst hup
    rw [(hj.across hk he).1]; exact walkLeft_across hk
  · subst hup
    rw [hu.1, hu.2.1]
    exact walkLeft_up hk (fun e => he ((toNat_even j).mpr e))
  · rw [Bool.not_eq_true] at hup; subst hup
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    rw [(toNat_double hp).1, pred_toNat hk']; exact walkLeft_down hk'
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj

/-! ## All trees -/

/-- Counts the free blocks of level `t` in the roots from `r` on, and `acc`. -/
def leaves (m : Mem) (h : Wf m) (t r acc : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := h.row hr'
    have hm := h.room _ hr'
    if t ≤ m.get (row r + 1) (by omega) then
      leaves m h t (r + 1) (leavesIn m (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega))
        t (by simp only [Mem.get_eq, ha.2.1, ha.2.2.1]; exact hm) 1 (m.get (row r + 1) (by omega))
        acc false ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩)
    else leaves m h t (r + 1) acc
  else acc
termination_by (count m) - r.toNat
decreasing_by
  all_goals
    have := h.few
    rw [UInt64.toNat_add]; simp; omega

/-- Counts the divided blocks in the roots from `r` on, and `acc`. -/
def dividedFrom (m : Mem) (h : Wf m) (r acc : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := h.row hr'
    have hm := h.room _ hr'
    dividedFrom m h (r + 1) (nodesIn m (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega))
      (by simp only [Mem.get_eq, ha.2.1, ha.2.2.1]; exact hm) 1 (m.get (row r + 1) (by omega)) acc
      false ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩)
  else acc
termination_by (count m) - r.toNat
decreasing_by
  have := h.few
  rw [UInt64.toNat_add]; simp; omega

/-- How many blocks are divided now.

It only reads, so it has no `@[export]`; `fitsAll` says why. Its C name is
`cada_tree_divided`. -/
def dividedAll (p : @& BlockTree) : UInt64 := dividedFrom p.mem p.wf 0 0

/-! ## The most that can be divided -/

/-- Adds up `2 ^ level - 1`, the divisions a root has room for, from root `r` on, and `acc`. -/
def mostFrom (m : Mem) (h : Wf m) (r acc : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have ha := h.row (by simpa [count, UInt64.lt_iff_toNat_lt] using hr)
    mostFrom m h (r + 1) (acc + (single (m.get (row r + 1) (by omega)) - 1))
  else acc
termination_by (count m) - r.toNat
decreasing_by
  have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
  have := h.few
  rw [UInt64.toNat_add]; simp; omega

/-- The most blocks that can be divided at one time, however the tree is used.

It only reads, so it has no `@[export]`; `fitsAll` says why. Its C name is
`cada_tree_most_divided`. -/
def mostDividedAll (p : @& BlockTree) : UInt64 := mostFrom p.mem p.wf 0 0

/-! ## The splits a list needs -/

/-- Half of `n + s - f`, rounded up, where none of it overflows. -/
@[inline] def shortage (n s f : UInt64) : UInt64 :=
  let x := if f ≤ n then n - f else 0
  let y := if f ≤ n then s else if f - n ≤ s then s - (f - n) else 0
  (x >>> (1 : UInt64)) + (y >>> (1 : UInt64)) + ((x ||| y) &&& 1)

/-- From order `k` up. `s` blocks of order `k` must be divided, and `acc` counts all from
the smallest order to this one. -/
def splitsFrom (m : Mem) (h : Wf m) (c : Wanted) (k s acc : UInt64) : UInt64 :=
  if hk : k < 64 then
    let n := c.mem.get k (by have := c.room; have : k.toNat < 64 := hk; omega)
    if n = 0 ∧ s = 0 then splitsFrom m h c (k + 1) 0 acc
    else
      let s' := shortage n s
        (leaves m h (k - m.get 4 (by have := h.table; simp; omega)) 0 0)
      splitsFrom m h c (k + 1) s' (acc + s')
  else if s = 0 then acc
  else 0x8000000000000003
termination_by 64 - k.toNat
decreasing_by
  all_goals
    have : k.toNat < 64 := hk
    rw [UInt64.toNat_add]; simp; omega

/-- How many blocks must be divided to take all the wanted blocks without a merge. An
answer of `2 ^ 63` or more is a refusal: `2 ^ 63 + 2` if one is below the smallest order,
`2 ^ 63 + 3` if splits alone are not enough.

It only reads, so it has no `@[export]`; `fitsAll` says why. Its C name is
`cada_tree_splits`. -/
def splitsAll (p : @& BlockTree) (c : @& Wanted) : UInt64 :=
  let mn := p.mem.get 4 (by have := p.wf.table; simp; omega)
  if noneBelow c mn 0 then splitsFrom p.mem p.wf c mn 0 0
  else 0x8000000000000002

end Cada.Core.BlockTree
