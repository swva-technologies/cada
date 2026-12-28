-- SPDX-License-Identifier: MIT
import Cada.Block.Spec
import Cada.BlockTree.Cheapest.Impl
import Cada.BlockTree.Cheapest.Refinement
import Cada.BlockTree.Cheapest.Spec
import Cada.BlockTree.Cheapest.Theorems
import Cada.BlockTree.Impl
import Cada.BlockTree.MostSplits.Impl
import Cada.BlockTree.MostSplits.Refinement
import Cada.BlockTree.MostSplits.Spec
import Cada.BlockTree.MostSplits.Theorems
import Cada.BlockTree.Number.Impl
import Cada.BlockTree.Number.Refinement
import Cada.BlockTree.Number.Spec
import Cada.BlockTree.Number.Theorems
import Cada.BlockTree.Rebuild.Impl
import Cada.BlockTree.Rebuild.Refinement
import Cada.BlockTree.Rebuild.Spec
import Cada.BlockTree.Rebuild.Theorems
import Cada.BlockTree.RebuildBlocks.Impl
import Cada.BlockTree.RebuildBlocks.Refinement
import Cada.BlockTree.RebuildBlocks.Spec
import Cada.BlockTree.RebuildBlocks.Theorems
import Cada.BlockTree.Refinement
import Cada.BlockTree.Spec
import Cada.BlockTree.Theorems
import Cada.Heap.Impl
import Cada.Heap.Refinement
import Cada.Heap.Spec
import Cada.Heap.Theorems
import Cada.Index.Impl
import Cada.Index.Refinement
import Cada.Memory.Impl
import Cada.Memory.Refinement
import Cada.Pool.Impl
import Cada.Pool.Refinement
import Cada.Pool.Spec
import Cada.Pool.Theorems
import Cada.Pool.Ticket.Impl
import Cada.Pool.Ticket.Refinement
import Cada.Pool.Ticket.Spec
import Cada.Pool.Ticket.Theorems
import Cada.Word.Impl
import Cada.Word.Refinement

/-!
# Proved allocator cores

Three allocators that work in offsets and log2 sizes, know nothing of any
kernel, and share two primitives: a block tree (a buddy allocator), a slot pool
(an occupancy bitmap), and a region heap made of the two.

`Spec` says what each must do, as executable definitions. `Impl` is the code that runs,
compiled to C, and `Refinement` proves that it does what `Spec` says. `Theorems` proves
the promised properties. All three have running cores.

Read `CadaAudit/Surface.lean` first: it restates every promised theorem.
-/
