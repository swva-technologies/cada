// SPDX-License-Identifier: MIT
//! Links the proved block tree. `crates/build/core.rs` says how.

#[path = "../build/core.rs"]
mod core;

use core::{Call, Core};

/// Every call of the core.
const CALLS: &[Call] = &[
    Call {
        name: "start",
        module: "BlockTree.Impl.Start",
        rust: "(min_order: u64, roots: u64, words: u64, memory: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
    },
    Call {
        name: "plan",
        module: "BlockTree.Impl.Plan",
        rust: "(tree: *mut u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "commit",
        module: "BlockTree.Impl.Commit",
        rust: "(tree: *mut u64, kind: u64, offset: u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t, uint64_t)",
    },
    Call {
        name: "take",
        module: "BlockTree.Impl.Take",
        rust: "(tree: *mut u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "place",
        module: "BlockTree.Impl.Place",
        rust: "(words: u64, demands_at: u64, demands: u64, tree: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
    },
    Call {
        name: "fits",
        module: "BlockTree.Impl.Fits",
        rust: "(tree: *const u64, wanted: *const u64) -> u64",
        c: "uint64_t(lean_object *, lean_object *)",
    },
    Call {
        name: "plan_merge",
        module: "BlockTree.Impl.Merge",
        rust: "(tree: *mut u64) -> *mut u64",
        c: "lean_object *(lean_object *)",
    },
    Call {
        name: "cheapest",
        module: "BlockTree.Cheapest.Impl",
        rust: "(tree: *mut u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "plan_at",
        module: "BlockTree.Cheapest.Impl",
        rust: "(tree: *mut u64, offset: u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
    Call {
        name: "splits",
        module: "BlockTree.Impl.Splits",
        rust: "(tree: *const u64, wanted: *const u64) -> u64",
        c: "uint64_t(lean_object *, lean_object *)",
    },
    Call {
        name: "divided",
        module: "BlockTree.Impl.Splits",
        rust: "(tree: *const u64) -> u64",
        c: "uint64_t(lean_object *)",
    },
    Call {
        name: "most_divided",
        module: "BlockTree.Impl.Splits",
        rust: "(tree: *const u64) -> u64",
        c: "uint64_t(lean_object *)",
    },
    Call {
        name: "rebuild",
        module: "BlockTree.Rebuild.Impl",
        rust: "(leaves: u64, words: *const u64, tree: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, lean_object *, lean_object *)",
    },
    Call {
        name: "plan_cheapest",
        module: "BlockTree.Cheapest.Impl",
        rust: "(tree: *mut u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "most_splits",
        module: "BlockTree.MostSplits.Impl",
        rust: "(tree: *const u64, wanted: *const u64) -> u64",
        c: "uint64_t(lean_object *, lean_object *)",
    },
    Call {
        name: "number",
        module: "BlockTree.Number.Impl",
        rust: "(tree: *const u64, offset: u64, order: u64) -> u64",
        c: "uint64_t(lean_object *, uint64_t, uint64_t)",
    },
    Call {
        name: "rebuild_blocks",
        module: "BlockTree.RebuildBlocks.Impl",
        rust: "(blocks: u64, words: *const u64, tree: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, lean_object *, lean_object *)",
    },
];

fn main() {
    Core {
        prefix: "cada_tree",
        modules: &[
            "Word.Impl",
            "BlockTree.Impl.Node",
            "BlockTree.Impl.Edit",
            "BlockTree.Impl.Commit",
            "BlockTree.Impl.Plan",
            "BlockTree.Impl.Carve",
            "BlockTree.Impl.Take",
            "BlockTree.Impl.Place",
            "BlockTree.Impl.Start",
            "BlockTree.Impl.Walk",
            "BlockTree.Impl.Fits",
            "BlockTree.Impl.Merge",
            "BlockTree.Cheapest.Impl",
            "BlockTree.Impl.Splits",
            "BlockTree.MostSplits.Impl",
            "BlockTree.Number.Impl",
            "BlockTree.Rebuild.Impl",
            "BlockTree.RebuildBlocks.Impl",
        ],
        borrowed: &[],
        calls: CALLS,
        readers: &[
            ("fits", "lp_Cada_Cada_Core_BlockTree_fitsAll"),
            ("splits", "lp_Cada_Cada_Core_BlockTree_splitsAll"),
            ("divided", "lp_Cada_Cada_Core_BlockTree_dividedAll"),
            ("most_divided", "lp_Cada_Cada_Core_BlockTree_mostDividedAll"),
            ("rebuild", "lp_Cada_Cada_Core_BlockTree_rebuildAll"),
            ("most_splits", "lp_Cada_Cada_Core_BlockTree_mostSplitsAll"),
            ("number", "lp_Cada_Cada_Core_BlockTree_numberAt"),
            (
                "rebuild_blocks",
                "lp_Cada_Cada_Core_BlockTree_rebuildBlocks",
            ),
        ],
    }
    .link();
}
