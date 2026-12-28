-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Impl.Commit
import Cada.BlockTree.Number.Spec

/-!
# A number for every block: the core

A root's tree has one word for each block the root can be divided into, and one that is not
used. The trees lie one after the other. So the number of a block is the address of its word,
less where the trees begin, less one unused word for each root so far.

The core only reads, and only the table of roots: not the trees.
-/

namespace Cada.Core.BlockTree

/-- The number of the block of order `ord` at `off`, or all ones if it cannot be a block of
the tree.

It only reads, so it has no `@[export]`; `fitsAll` says why. Its C name is
`cada_tree_number`. -/
def numberAt (p : @& BlockTree) (off ord : UInt64) : UInt64 :=
  let r := findRoot p.mem p.wf off 0
  if hr : r < p.mem.get 5 (by have := p.wf.table; simp; omega) then
    have ha := p.wf.row (r := r) (by simpa [count, UInt64.lt_iff_toNat_lt] using hr)
    let d := off - p.mem.get (row r) (by omega)
    let l := p.mem.get (row r + 1) (by omega)
    let mn := p.mem.get 4 (by have := p.wf.table; simp; omega)
    if mn ≤ ord ∧ ord - mn ≤ l ∧ (d >>> ord) <<< ord = d then
      p.mem.get (row r + 2) (by omega) + (single (l - (ord - mn)) + d >>> ord) -
        (7 + 3 * p.mem.get 5 (by have := p.wf.table; simp; omega) + r)
    else 0xffffffffffffffff
  else 0xffffffffffffffff

end Cada.Core.BlockTree
