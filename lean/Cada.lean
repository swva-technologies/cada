-- SPDX-License-Identifier: MIT
import Cada.Block.Spec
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
import Init
import Init
import Cada.Spec.BlockTree
import Cada.Spec.Rebuild
import Cada.Spec.Cheapest
import Cada.Spec.Heap
import Cada.Theorems.Tree
import Cada.Theorems.BlockTree
import Cada.Theorems.Placement
import Cada.Theorems.Admission
import Cada.Theorems.Division
import Cada.Theorems.Rebuild
import Cada.Theorems.Cheapest
import Cada.Theorems.Heap
import Cada.Core.NodeWord
import Cada.Core.TreeShape
import Cada.Core.TreeEdit
import Cada.Core.BlockTree
import Cada.Core.TreePlan
import Cada.Core.TreeWalk
import Cada.Core.TreeFits
import Cada.Core.TreeSplits
import Cada.Core.TreeMerge
import Cada.Core.TreeCheapest
import Cada.Core.TreeStep
import Cada.Core.TreeCarve
import Cada.Core.TreeTake
import Cada.Core.TreePlace
import Cada.Core.TreeStart
import Cada.Core.TreeRebuild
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
import Cada.Refinement.Carve
import Cada.Refinement.BlockTree
import Cada.Refinement.Division
import Cada.Refinement.Rebuild
import Cada.Refinement.Cheapest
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
