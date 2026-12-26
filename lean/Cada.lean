-- SPDX-License-Identifier: MIT
import Cada.Block.Spec
import Cada.BlockTree.Cheapest.Impl
import Cada.BlockTree.Cheapest.Refinement
import Cada.BlockTree.Cheapest.Spec
import Cada.BlockTree.Cheapest.Theorems
import Cada.BlockTree.Impl
import Cada.BlockTree.Rebuild.Impl
import Cada.BlockTree.Rebuild.Refinement
import Cada.BlockTree.Rebuild.Spec
import Cada.BlockTree.Rebuild.Theorems
import Cada.BlockTree.Refinement
import Cada.BlockTree.Spec
import Cada.BlockTree.Theorems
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
import Cada.Spec.Heap
import Cada.Theorems.Heap
import Cada.Core.SlotBits
import Cada.Core.Links
import Cada.Core.HeapWords
import Cada.Core.HeapLists
import Cada.Core.HeapState
import Cada.Core.HeapLocate
import Cada.Core.HeapFind
import Cada.Core.HeapMark
import Cada.Core.HeapSlab
import Cada.Core.HeapTake
import Cada.Core.HeapAlloc
import Cada.Core.HeapFree
import Cada.Core.HeapStart
import Cada.Core.HeapReserve
import Cada.Core.Heap
import Cada.Refinement.Heap

/-!
# Proved allocator cores

Three allocators that work in offsets and log2 sizes, know nothing of any
kernel, and share two primitives: a block tree (a buddy allocator), a slot pool
(an occupancy bitmap), and a region heap made of the two.

`Spec` says what each must do, as executable definitions. `Impl` is the code that runs,
compiled to C, and `Refinement` proves that it does what `Spec` says. `Theorems` proves
the promised properties. Modules not yet in units have the code in `Core`. All three have
running cores.

Read `CadaAudit/Surface.lean` first: it restates every promised theorem.
-/
