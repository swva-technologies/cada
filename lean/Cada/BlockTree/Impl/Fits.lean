-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Impl.Plan
import Cada.BlockTree.Impl.Walk

/-!
# Block tree: admission

`fits` says whether blocks of many orders could all be taken now. The caller
gives one word for each order from 0 to 63: how many blocks of that order it wants.
The core only reads: it changes neither the tree nor the answer words.

From the largest order down, it compares what is wanted so far with the room there
is, both counted in blocks of the present order. It counts the room only at
orders that are wanted.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree)

/-! ## The room in one tree -/

/-- Counts the blocks of level `t` that lie wholly free from node `j` on, and `acc`. If
`up`, node `j` is counted already. -/
def roomIn (m : Mem) (a l t : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64) (up : Bool)
    (hj : InTree j.toNat k.toNat l.toNat) : UInt64 :=
  if hup : up = true then
    if hk : k < l then
      have hu := hj.up hk
      if he : j &&& 1 = 0 then roomIn m a l t h (j + 1) k acc false (hj.across hk he).2
      else roomIn m a l t h (j >>> (1 : UInt64)) (k + 1) acc true
        (by rw [hu.1, hu.2.1]; exact hu.2.2)
    else acc
  else
    let w := m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)
    if test w (31 + k) then roomIn m a l t h j k (acc + single (k - t)) true hj
    else if hk : t < k ∧ someRegion w t = true then
      have hk' : 0 < k.toNat := by have : t.toNat < k.toNat := hk.1; omega
      roomIn m a l t h (j + j) (k - 1) acc false (hj.halves' h.level hk').1
    else roomIn m a l t h j k acc true hj
termination_by walkLeft l.toNat j.toNat k.toNat up
decreasing_by
  · subst hup
    rw [(hj.across hk he).1]; exact walkLeft_across hk
  · subst hup
    rw [hu.1, hu.2.1]
    exact walkLeft_up hk (fun e => he ((toNat_even j).mpr e))
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj
  · rw [Bool.not_eq_true] at hup; subst hup
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    rw [(toNat_double hp).1, pred_toNat hk']; exact walkLeft_down hk'
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj

/-! ## The room in all trees -/

/-- Counts the blocks of level `t` in the wholly free regions of the roots from `r` on, and
`acc`. -/
def rooms (m : Mem) (h : Wf m) (t r acc : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := h.row hr'
    have hm := h.room _ hr'
    if t ≤ m.get (row r + 1) (by omega) then
      rooms m h t (r + 1) (roomIn m (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega)) t
        (by simp only [Mem.get_eq, ha.2.1, ha.2.2.1]; exact hm) 1 (m.get (row r + 1) (by omega)) acc
        false ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩)
    else rooms m h t (r + 1) acc
  else acc
termination_by (count m) - r.toNat
decreasing_by
  all_goals
    have := h.few
    rw [UInt64.toNat_add]; simp; omega

/-! ## The answer -/

/-- One word for each order: how many blocks of it are wanted. -/
structure Wanted where
  /-- The words. -/
  mem : Mem
  /-- There is one for each order. -/
  room : 64 ≤ mem.size

/-- No block of an order below `mn`, from `k` on, is wanted. -/
def noneBelow (c : Wanted) (mn k : UInt64) : Bool :=
  if hk : k < 64 ∧ k < mn then
    if c.mem.get k (by have := c.room; have : k.toNat < 64 := hk.1; omega) = 0 then
      noneBelow c mn (k + 1)
    else false
  else true
termination_by 64 - k.toNat
decreasing_by
  have : k.toNat < 64 := hk.1
  rw [UInt64.toNat_add]; simp; omega

/-- Compares what is wanted with the room, from order `k` down. `need` is what is wanted
of larger orders, counted in blocks of order `k + 1`. -/
def fitsFrom (m : Mem) (h : Wf m) (c : Wanted) (k need : UInt64) (hk : k < 64) : UInt64 :=
  let mn := m.get 4 (by have := h.table; simp; omega)
  if mn ≤ k then
    let n := c.mem.get k (by have := c.room; have : k.toNat < 64 := hk; omega)
    if n = 0 then
      if h0 : 0 < k then
        fitsFrom m h c (k - 1) (need + need) (by
          have h1 : k.toNat < 64 := hk; have h2 : 0 < k.toNat := h0
          show (k - 1).toNat < 64; rw [pred_toNat h2]; omega)
      else 0
    else
      let r := rooms m h (k - mn) 0 0
      if n ≤ r ∧ need + need + n ≤ r then
        if h0 : 0 < k then
          fitsFrom m h c (k - 1) (need + need + n) (by
            have h1 : k.toNat < 64 := hk; have h2 : 0 < k.toNat := h0
            show (k - 1).toNat < 64; rw [pred_toNat h2]; omega)
        else 0
      else 3
  else 0
termination_by k.toNat
decreasing_by all_goals (have h2 : 0 < k.toNat := h0; rw [pred_toNat h2]; omega)

/-- Whether all the wanted blocks could be taken now: 0 yes, 2 one is below the smallest
order, 3 no.

It has no `@[export]`. Lean makes an exported function the owner of its arguments,
and one that only reads them would then have to release them, which needs Lean's
runtime. `crates/cada-tree/build.rs` gives this one its C name, `cada_tree_fits`. -/
def fitsAll (p : @& BlockTree) (c : @& Wanted) : UInt64 :=
  if noneBelow c (p.mem.get 4 (by have := p.wf.table; simp; omega)) 0 then
    fitsFrom p.mem p.wf c 63 0 (by decide)
  else 2

end Cada.Core.BlockTree
