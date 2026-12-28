-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Rebuild.Spec

/-!
# Block tree: a tree from all its blocks

`fromBlocks` makes a tree again from its leaves. A kernel that keeps an object for every
block, divided or not, gives its caller all of them, and in any order. `fromAllBlocks` takes
that list. It finds out for itself which blocks are divided, and it refuses a list that lacks
one of them, although the leaves alone would cover the roots.

Each entry says whether somebody holds the block. What it says of a divided block is ignored.

The blocks are taken from the largest order down, going through the list once for each order.
A block is taken if it is free. If it is not, the block it is a half of must be held by now:
that one is given back and split, and then its half is free. So a block can only be taken
after the one it was divided from, and only once. At the end every block of the tree was in the
list exactly if nothing is free. Then the leaves that nobody holds are given back.
-/

namespace Cada.BlockTree

/-- Takes the block `b` if it is free, or divides the held block that it is a half of. -/
def takeBlock (s : State) (b : Block) : Except Refusal State :=
  match commit s (.take b) with
  | .ok s' => .ok s'
  | .error r =>
    if b.order < s.config.maxOrder then
      [.release (b.above (b.order + 1)), .split (b.above (b.order + 1)), .take b].foldlM commit s
    else .error r

/-- Takes the blocks of order `k` in the list. -/
def takeOrder (s : State) (k : Nat) : List Leaf → Except Unfit State
  | [] => .ok s
  | l :: rest =>
    if l.block.order = k then
      match takeBlock s l.block with
      | .ok s' => takeOrder s' k rest
      | .error _ => .error .badLeaf
    else takeOrder s k rest

/-- Takes the blocks of order `k`, then those of order `k - 1`, down to the smallest order. -/
def takeOrders (s : State) (list : List Leaf) : Nat → Except Unfit State
  | 0 => takeOrder s 0 list
  | k + 1 =>
    match takeOrder s (k + 1) list with
    | .error e => .error e
    | .ok s' => if s.minOrder < k + 1 then takeOrders s' list k else .ok s'

/-- The tree over the roots of `c` that has these blocks, divided ones too. -/
def fromAllBlocks (c : Config) (list : List Leaf) : Except Unfit State :=
  match start c with
  | .error _ => .error .badConfig
  | .ok s =>
    if list.all fun l => c.minOrder ≤ l.block.order ∧ l.block.order ≤ c.maxOrder then
      match takeOrders s list c.maxOrder with
      | .error e => .error e
      | .ok s' => if s'.free = [] then .ok (freeLeaves s' list) else .error .gap
    else .error .badLeaf

end Cada.BlockTree
