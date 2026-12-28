-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Impl.Splits
import Cada.BlockTree.MostSplits.Spec

/-!
# A number of splits that is always enough: the core

Where `splitsAll` accepts, its answer is the answer. Otherwise `boundFrom` adds up how far the
largest free block is above each wanted block, and stops at what can still be divided.

The sum goes over the orders below the largest free block: at each, every wanted block of that
order or a smaller one adds one.

The core only reads: it changes neither the tree nor the answer words.
-/

namespace Cada.Core.BlockTree

/-- `x + y`, but no more than `most`. -/
@[inline] def addUpTo (most x y : UInt64) : UInt64 := if most - x ≤ y then most else x + y

/-- Whether a free block has an order above `k`. Bit `b` of `w` says that one has the order
`mn + b`. -/
@[inline] def freeAbove (w mn k : UInt64) : Bool :=
  if mn ≤ k then (w >>> (k - mn)) >>> (1 : UInt64) ≠ 0 else w ≠ 0

/-- From order `k` up. `sum` blocks of smaller orders are wanted, and `acc` counts what the
smaller orders add. Neither goes above `most`. -/
def boundFrom (c : Wanted) (w mn most k sum acc : UInt64) : UInt64 :=
  if hk : k < 64 then
    if freeAbove w mn k then
      let sum' := addUpTo most sum
        (c.mem.get k (by have := c.room; have : k.toNat < 64 := hk; omega))
      boundFrom c w mn most (k + 1) sum' (addUpTo most acc sum')
    else acc
  else acc
termination_by 64 - k.toNat
decreasing_by
  have : k.toNat < 64 := hk
  rw [UInt64.toNat_add]; simp; omega

/-- A number of splits that is enough to take all the wanted blocks, whatever the kernel
answers.

It only reads, so it has no `@[export]`; `fitsAll` says why. Its C name is
`cada_tree_most_splits`. -/
def mostSplitsAll (p : @& BlockTree) (c : @& Wanted) : UInt64 :=
  let n := splitsAll p c
  if n < 0x8000000000000000 then n
  else boundFrom c (gather p.mem p.wf 0 0 &&& 0x7fffffff)
    (p.mem.get 4 (by have := p.wf.table; simp; omega)) (mostDividedAll p - dividedAll p) 0 0 0

end Cada.Core.BlockTree
