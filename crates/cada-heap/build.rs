// SPDX-License-Identifier: MIT
//! Links the proved region heap. `crates/build/core.rs` says how.

#[path = "../build/core.rs"]
mod core;

use core::{Call, Core};

/// Every call of the core.
const CALLS: &[Call] = &[
    Call {
        name: "start",
        module: "Core.Heap",
        rust: "(align_order: u64, words: u64, tree: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, uint64_t, lean_object *)",
    },
    Call {
        name: "alloc",
        module: "Core.Heap",
        rust: "(heap: *mut u64, size: u64, align: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
    Call {
        name: "free",
        module: "Core.Heap",
        rust: "(heap: *mut u64, offset: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "usable_size",
        module: "Core.Heap",
        rust: "(heap: *mut u64, offset: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
];

fn main() {
    Core {
        prefix: "cada_heap",
        modules: &[
            "Core.SlotBits",
            "Core.HeapWords",
            "Core.HeapLists",
            "Core.HeapLocate",
            "Core.HeapFind",
            "Core.HeapMark",
            "Core.HeapSlab",
            "Core.HeapTake",
            "Core.HeapAlloc",
            "Core.HeapFree",
            "Core.HeapStart",
            "Core.HeapReserve",
            "Core.Heap",
        ],
        borrowed: &[
            "Word.Impl",
            "BlockTree.Impl.Node",
            "BlockTree.Impl.Edit",
            "BlockTree.Impl.Commit",
            "BlockTree.Impl.Plan",
            "BlockTree.Impl.Carve",
            "BlockTree.Impl.Take",
            "BlockTree.Impl.Place",
        ],
        calls: CALLS,
        readers: &[],
    }
    .link();
}
