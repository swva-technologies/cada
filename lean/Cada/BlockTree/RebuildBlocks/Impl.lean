-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Rebuild.Impl

/-!
# Block tree: a tree from all its blocks

The blocks are in the caller's memory as the leaves of `rebuildAll` are: two words each, an
offset, and twice an order, plus 1 if the block is held. The list is read once for each order,
from the largest down, and every block of that order is taken. If it is not free, the block
around it, which must have been taken before, is given back and split first.

When all are taken, a plan for a smallest block finds something exactly if a byte is still
free. If not, the blocks that nobody holds are given back. That is refused for a divided block,
and so changes nothing.
-/

namespace Cada.Core.BlockTree

/-- Whether the orders of the blocks from `i` on are from `min` to `top`. -/
def ordersFit (n : UInt64) (c : @& Leaves n) (min top : UInt64) (i : UInt64) : Bool :=
  if h : i < n then
    have ha := c.addr h
    let ord := c.mem.get (i + i + 1) (by omega) >>> 1
    if ord < min then false else if top < ord then false else ordersFit n c min top (i + 1)
  else true
termination_by n.toNat - i.toNat
decreasing_by (have h : i.toNat < n.toNat := h; rw [(c.addr h).2.2.2]; omega)

/-- Takes a block, after dividing the block around it if that is held. Status 0 if it did. -/
def takeBlock (p : BlockTree) (off ord top : UInt64) : BlockTree :=
  let q := commit p 0 off ord
  if q.mem.get 0 (by have := q.wf.table; simp; omega) = 0 then q
  else if ord < top then
    let k := ord + 1
    let a := (off >>> k) <<< k
    let r := commit q 3 a k
    if r.mem.get 0 (by have := r.wf.table; simp; omega) = 0 then
      let t := commit r 1 a k
      if t.mem.get 0 (by have := t.wf.table; simp; omega) = 0 then commit t 0 off ord else t
    else r
  else q

/-- Takes the blocks of order `k` from the block `i` of the list on: status 0 if all could be
taken, and 4 if not. -/
def takeOrder (n : UInt64) (c : @& Leaves n) (top k : UInt64) (p : BlockTree) (i : UInt64) :
    BlockTree :=
  if h : i < n then
    have ha := c.addr h
    let ord := c.mem.get (i + i + 1) (by omega) >>> 1
    if ord = k then
      let q := takeBlock p (c.mem.get (i + i) (by omega)) ord top
      have hq : 4 ≤ q.mem.size := by have := q.wf.table; omega
      if q.mem.get 0 (by simp; omega) = 0 then takeOrder n c top k q (i + 1)
      else ⟨status q.mem hq 4, (q.wf.quiet (status_quiet hq 4)).1⟩
    else takeOrder n c top k p (i + 1)
  else ⟨status p.mem (by have := p.wf.table; omega) 0, (p.wf.quiet (status_quiet _ 0)).1⟩
termination_by n.toNat - i.toNat
decreasing_by all_goals (have h : i.toNat < n.toNat := h; rw [(c.addr h).2.2.2]; omega)

/-- Takes the blocks of order `k`, and of every order below it down to `min`. -/
def takeOrders (n : UInt64) (c : @& Leaves n) (min top k : UInt64) (p : BlockTree) : BlockTree :=
  let q := takeOrder n c top k p 0
  if q.mem.get 0 (by have := q.wf.table; simp; omega) = 0 then
    if min < k then takeOrders n c min top (k - 1) q else q
  else q
termination_by k.toNat
decreasing_by
  rename_i h
  have h : min.toNat < k.toNat := h
  rw [pred_toNat (by omega)]; omega

/-- After every block of the list was taken: gives back those that are not held. Status 7 if
something is free, so that the list left it out. `min` is the smallest order. -/
def finish (n : UInt64) (c : @& Leaves n) (min : UInt64) (p : BlockTree) : BlockTree :=
  let q := plan p min
  have hq : 4 ≤ q.mem.size := by have := q.wf.table; omega
  if q.mem.get 0 (by simp; omega) = 0 then
    ⟨status q.mem hq 7, (q.wf.quiet (status_quiet hq 7)).1⟩
  else freeFrom n c q 0

/-- Divides a tree that has just started so that these `n` are its blocks, divided ones
included: status 0 if they are now, 4 if a block does not fit or a divided block is missing, and
7 if the blocks leave part of the roots out. After a refusal the tree is still a tree, but it is
for the caller to start again.

It only reads the list, so it has no `@[export]`; `fitsAll` says why. Its C name is
`cada_tree_rebuild_blocks`. -/
def rebuildBlocks (n : UInt64) (c : @& Leaves n) (p : BlockTree) : BlockTree :=
  let top := topFrom p.mem p.wf 0 0
  let min := p.mem.get 4 (by have := p.wf.table; simp; omega)
  if ordersFit n c min top 0 then
    let q := takeOrders n c min top top p
    if q.mem.get 0 (by have := q.wf.table; simp; omega) = 0 then finish n c min q else q
  else ⟨status p.mem (by have := p.wf.table; omega) 4, (p.wf.quiet (status_quiet _ 4)).1⟩

end Cada.Core.BlockTree
