// SPDX-License-Identifier: MIT
//! Makes the vectors from the specification on every build, so that they cannot
//! be older than it, and passes the linker script to the bare-metal program.
//!
//! It also tests how the cores' C is compiled. For their target, the load and the store
//! that they trust must each be one instruction. When undefined behavior is to stop the
//! tests, a planted program must be stopped.

use std::env;
use std::error::Error;
use std::fs;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "../build/c.rs"]
mod c;

fn main() -> Result<(), Box<dyn Error>> {
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    let root = here.join("../..").canonicalize()?;
    let out = PathBuf::from(env::var("OUT_DIR")?);
    let script = here.join("image.ld");
    for input in [
        root.join("lean/Cada"),
        root.join("lean/CadaAudit/Primitives.lean"),
        root.join("crates/build"),
        here.join("PoolVectors.lean"),
        here.join("TreeVectors.lean"),
        here.join("HeapVectors.lean"),
        script.clone(),
    ] {
        println!("cargo::rerun-if-changed={}", input.display());
    }
    lake(
        &root,
        &[
            "build",
            "Cada.Pool.Ticket.Spec",
            "Cada.BlockTree.MostSplits.Spec",
            "Cada.BlockTree.Number.Spec",
            "Cada.BlockTree.RebuildBlocks.Spec",
            "Cada.BlockTree.Cheapest.Spec",
            "Cada.Heap.Spec",
            "CadaAudit.Primitives:c",
        ],
    )?;
    for (generator, vectors) in [
        ("PoolVectors.lean", "pool.vectors"),
        ("TreeVectors.lean", "tree.vectors"),
        ("HeapVectors.lean", "heap.vectors"),
    ] {
        let generator = here.join(generator);
        let generator = generator.to_str().ok_or("the path is not UTF-8")?;
        let text = lake(&root, &["env", "lean", "--run", generator])?;
        fs::write(out.join(vectors), text)?;
    }
    let prefix = String::from_utf8(lake(&root, &["env", "lean", "--print-prefix"])?)?;
    let toolchain = Path::new(prefix.trim());
    let target = env::var("TARGET")?;
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
        println!("cargo::rustc-link-arg-bins=-T{}", script.display());
        check_primitives(&root, toolchain, &target, &out)?;
    } else if c::traps() {
        check_trap(toolchain, &target, &out)?;
    }
    Ok(())
}

/// `ldr x0, [x0, x1, lsl #3]` and `ret`.
const LOAD: [u32; 2] = [0xf861_7800, 0xd65f_03c0];
/// `str x2, [x0, x1, lsl #3]` and `ret`.
const STORE: [u32; 2] = [0xf821_7802, 0xd65f_03c0];

/// Fails unless the C text of `Mem.get` and `Mem.set`, compiled alone, is one load and one
/// store. The planted function must not pass for a load.
fn check_primitives(
    root: &Path,
    toolchain: &Path,
    target: &str,
    out: &Path,
) -> Result<(), Box<dyn Error>> {
    let object = out.join("primitives.o");
    let source = root.join(".lake/build/ir/CadaAudit/Primitives.c");
    c::compile(toolchain, target, &source, &object)?;
    let script = out.join("primitive.ld");
    fs::write(&script, "SECTIONS { .text : { *(.text .text.*) } }\n")?;
    for (name, expected, same) in [
        ("loadAlone", LOAD, true),
        ("storeAlone", STORE, true),
        ("plantedLoad", LOAD, false),
    ] {
        // Only the bytes of this function are kept.
        let code = out.join(name);
        c::run(
            Command::new(toolchain.join("bin/ld.lld"))
                .args(["--gc-sections", "--oformat=binary"])
                .arg(format!("--entry=lp_Cada_CadaAudit_{name}"))
                .arg("-T")
                .arg(&script)
                .arg("-o")
                .arg(&code)
                .arg(&object),
        )?;
        let code: Vec<u32> = fs::read(&code)?
            .chunks(4)
            .map(|b| b.iter().rev().fold(0, |word, b| word << 8 | u32::from(*b)))
            .collect();
        if code.is_empty() {
            return Err(format!("CadaAudit.{name} has no code: the check read nothing").into());
        }
        if (code == expected) != same {
            return Err(format!(
                "CadaAudit.{name} compiles to {code:08x?}, and {expected:08x?} is {}",
                if same { "expected" } else { "refused" }
            )
            .into());
        }
    }
    Ok(())
}

/// A program that shifts a word by all of its 64 bits, which C does not define. If that does
/// not stop it, it stops with another signal.
const PLANTED: &str = "volatile unsigned long long by = 64, word = 1;\n\
    void _start(void) {\n    word = word << by;\n    \
    *(volatile char *)1 = 0;\n    for (;;) { }\n}\n";

/// Fails unless undefined behavior stops a program that is compiled as the cores are.
fn check_trap(toolchain: &Path, target: &str, out: &Path) -> Result<(), Box<dyn Error>> {
    let (source, object, program) = (
        out.join("planted.c"),
        out.join("planted.o"),
        out.join("planted"),
    );
    fs::write(&source, PLANTED)?;
    c::compile(toolchain, target, &source, &object)?;
    c::run(
        Command::new(toolchain.join("bin/ld.lld"))
            .arg("-o")
            .arg(&program)
            .arg(&object),
    )?;
    // Linux's numbers for an illegal instruction and a breakpoint: x86-64 traps with the
    // one and AArch64 with the other.
    let ended = Command::new(&program).status()?.signal();
    if !matches!(ended, Some(4 | 5)) {
        return Err(format!("undefined behavior did not trap: signal {ended:?}").into());
    }
    Ok(())
}

/// Runs Lake at the repository root and returns what it printed.
fn lake(root: &Path, arguments: &[&str]) -> Result<Vec<u8>, Box<dyn Error>> {
    let done = Command::new("lake")
        .args(arguments)
        .current_dir(root)
        .output()
        .map_err(|e| format!("lake: {e} (`cargo xtask setup` installs the Lean toolchain)"))?;
    if done.status.success() {
        return Ok(done.stdout);
    }
    // Lean prints its errors to the standard output.
    let said = [done.stdout, done.stderr].concat();
    let said = String::from_utf8_lossy(&said);
    Err(format!("lake {arguments:?} failed:\n{said}").into())
}
