// SPDX-License-Identifier: MIT
//! Links the proved slot pool. `crates/build/core.rs` says how.

#[path = "../build/core.rs"]
mod core;

use core::{Call, Core};

/// Every call of the core.
const CALLS: &[Call] = &[
    Call {
        name: "words",
        module: "Pool.Impl.Start",
        rust: "(capacity: u64, batch: u64) -> u64",
        c: "uint64_t(uint64_t, uint64_t)",
    },
    Call {
        name: "start",
        module: "Pool.Impl.Start",
        rust: "(capacity: u64, batch: u64, first: u64, last: u64, name: u64, memory: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
    },
    Call {
        name: "take",
        module: "Pool.Impl.Take",
        rust: "(pool: *mut u64) -> *mut u64",
        c: "lean_object *(lean_object *)",
    },
    Call {
        name: "take_many",
        module: "Pool.Impl.Take",
        rust: "(pool: *mut u64, most: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "take_run",
        module: "Pool.Impl.Run",
        rust: "(pool: *mut u64, length: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "resolve",
        module: "Pool.Impl.State",
        rust: "(pool: *mut u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "release_handle",
        module: "Pool.Impl.State",
        rust: "(pool: *mut u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "release_many",
        module: "Pool.Impl.Give",
        rust: "(pool: *mut u64, handles: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "close",
        module: "Pool.Impl.Close",
        rust: "(pool: *mut u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "reuse",
        module: "Pool.Impl.Close",
        rust: "(pool: *mut u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "next_used",
        module: "Pool.Impl.Close",
        rust: "(pool: *mut u64, start: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "release_all",
        module: "Pool.Impl.End",
        rust: "(pool: *mut u64) -> *mut u64",
        c: "lean_object *(lean_object *)",
    },
    Call {
        name: "resolve_ticket",
        module: "Pool.Ticket.Impl",
        rust: "(pool: *mut u64, name: u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
    Call {
        name: "release_ticket",
        module: "Pool.Ticket.Impl",
        rust: "(pool: *mut u64, name: u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
    Call {
        name: "close_ticket",
        module: "Pool.Ticket.Impl",
        rust: "(pool: *mut u64, name: u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
    Call {
        name: "reuse_ticket",
        module: "Pool.Ticket.Impl",
        rust: "(pool: *mut u64, name: u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
];

fn main() {
    Core {
        prefix: "cada_pool",
        modules: &[
            "Word.Impl",
            "Index.Impl",
            "Pool.Impl.State",
            "Pool.Impl.Take",
            "Pool.Impl.Give",
            "Pool.Impl.Close",
            "Pool.Ticket.Impl",
            "Pool.Impl.Start",
            "Pool.Impl.End",
            "Pool.Impl.Run",
        ],
        borrowed: &[],
        calls: CALLS,
        readers: &[],
    }
    .link();
}
