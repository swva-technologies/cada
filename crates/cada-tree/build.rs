// SPDX-License-Identifier: MIT
//! Links the proved block tree. `crates/build/core.rs` says how.

#[path = "../build/core.rs"]
mod core;

use core::{Call, Core};

/// Every call of the core.
const CALLS: &[Call] = &[
    Call {
        name: "start",
        module: "Core.TreeStart",
        rust: "(min_order: u64, roots: u64, words: u64, memory: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
    },
    Call {
        name: "plan",
        module: "Core.TreePlan",
        rust: "(tree: *mut u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "commit",
        module: "Core.BlockTree",
        rust: "(tree: *mut u64, kind: u64, offset: u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t, uint64_t)",
    },
    Call {
        name: "take",
        module: "Core.TreeTake",
        rust: "(tree: *mut u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "place",
        module: "Core.TreePlace",
        rust: "(words: u64, demands_at: u64, demands: u64, tree: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
    },
    Call {
        name: "fits",
        module: "Core.TreeFits",
        rust: "(tree: *const u64, wanted: *const u64) -> u64",
        c: "uint64_t(lean_object *, lean_object *)",
    },
    Call {
        name: "plan_merge",
        module: "Core.TreeMerge",
        rust: "(tree: *mut u64) -> *mut u64",
        c: "lean_object *(lean_object *)",
    },
    Call {
        name: "cheapest",
        module: "Core.TreeCheapest",
        rust: "(tree: *mut u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "plan_at",
        module: "Core.TreeStep",
        rust: "(tree: *mut u64, offset: u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
    Call {
        name: "splits",
        module: "Core.TreeSplits",
        rust: "(tree: *const u64, wanted: *const u64) -> u64",
        c: "uint64_t(lean_object *, lean_object *)",
    },
    Call {
        name: "divided",
        module: "Core.TreeSplits",
        rust: "(tree: *const u64) -> u64",
        c: "uint64_t(lean_object *)",
    },
    Call {
        name: "most_divided",
        module: "Core.TreeSplits",
        rust: "(tree: *const u64) -> u64",
        c: "uint64_t(lean_object *)",
    },
    Call {
        name: "rebuild",
        module: "Core.TreeRebuild",
        rust: "(leaves: u64, words: *const u64, tree: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, lean_object *, lean_object *)",
    },
];

fn main() {
    Core {
        prefix: "cada_tree",
        modules: &[
            "Word.Impl",
            "Core.NodeWord",
            "Core.TreeEdit",
            "Core.BlockTree",
            "Core.TreePlan",
            "Core.TreeCarve",
            "Core.TreeTake",
            "Core.TreePlace",
            "Core.TreeStart",
            "Core.TreeWalk",
            "Core.TreeFits",
            "Core.TreeMerge",
            "Core.TreeCheapest",
            "Core.TreeStep",
            "Core.TreeSplits",
            "Core.TreeRebuild",
        ],
        borrowed: &[],
        calls: CALLS,
        readers: &[
            ("fits", "lp_Cada_Cada_Core_BlockTree_fitsAll"),
            ("splits", "lp_Cada_Cada_Core_BlockTree_splitsAll"),
            ("divided", "lp_Cada_Cada_Core_BlockTree_dividedAll"),
            ("most_divided", "lp_Cada_Cada_Core_BlockTree_mostDividedAll"),
            ("rebuild", "lp_Cada_Cada_Core_BlockTree_rebuildAll"),
        ],
    }
    .link();
}
