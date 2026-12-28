-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Spec

/-!
# Block tree: a number for every block

For a grant every block of the tree, divided or not, is one kernel object, and a caller keeps
something for each of them. `Config.number c b` is the place of block `b` in a table: it
depends on the configuration alone, so it is the same for as long as the block exists and
whenever it comes back.

The blocks of the first root come first, then those of the second, and so on. Within a root
the larger blocks come before the smaller, and those of one order go by offset. So the two
halves of a block are next to each other.
-/

namespace Cada.BlockTree

/-- `b` can be a block of a tree over these roots: it is aligned, no smaller than the
smallest block, and lies in one root. -/
def Config.Places (c : Config) (b : Block) : Prop :=
  b.Aligned ∧ c.minOrder ≤ b.order ∧ ∃ r ∈ c.roots, b.Inside r

/-- It can be decided. -/
instance (c : Config) (b : Block) : Decidable (c.Places b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The number of `b` among the blocks of these roots, with `m` the smallest order. -/
def numberFrom (m : Nat) (b : Block) : List Block → Nat
  | [] => 0
  | r :: rest =>
    if b.Inside r then 2 ^ (r.order - b.order) - 1 + (b.offset - r.offset) / 2 ^ b.order
    else 2 ^ (r.order - m + 1) - 1 + numberFrom m b rest

/-- The number of block `b`. It means something for a block that `Places` accepts. -/
def Config.number (c : Config) (b : Block) : Nat := numberFrom c.minOrder b c.roots

/-- How many numbers there are: the most blocks that can be divided, two halves for each,
and the roots. -/
def Config.numbers (c : Config) : Nat := 2 * c.maxNodes + c.roots.length

end Cada.BlockTree
