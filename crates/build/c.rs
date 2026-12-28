// SPDX-License-Identifier: MIT
//! Compiles C as the cores are compiled. The build scripts of the cores and of the test
//! program share it, so that what the test program checks is what the cores get.

use std::env;
use std::path::Path;
use std::process::Command;

/// If this is set, C with undefined behavior stops the program instead of going on.
/// `cargo xtask test` sets it for a second run of the tests.
const TRAP: &str = "CADA_TRAP_UNDEFINED";

/// Whether undefined behavior stops the program.
pub(crate) fn traps() -> bool {
    env::var_os(TRAP).is_some()
}

/// Compiles one file of C for a Rust target.
pub(crate) fn compile(
    toolchain: &Path,
    target: &str,
    source: &Path,
    object: &Path,
) -> Result<(), String> {
    println!("cargo::rerun-if-env-changed={TRAP}");
    let mut clang = Command::new(toolchain.join("bin/clang"));
    clang
        .args(target_flags(target)?)
        .args(["-std=c11", "-O2", "-ffreestanding", "-nostdinc"])
        .args(["-ffunction-sections", "-Wall", "-Werror"])
        // Lean emits labels and temporaries it does not always use.
        .args(["-Wno-unused-label", "-Wno-unused-variable"])
        .args(["-Wno-unused-value", "-Wno-unused-but-set-variable"])
        .arg("-isystem")
        .arg(toolchain.join("include/clang"))
        .arg("-isystem")
        .arg(toolchain.join("include"));
    if traps() {
        // A trap is one instruction, so this needs no runtime either.
        clang.args(["-fsanitize=undefined", "-fsanitize-trap=undefined"]);
    }
    run(clang.arg("-c").arg(source).arg("-o").arg(object))?;
    Ok(())
}

/// The compiler flags that match a Rust target's code generation.
fn target_flags(target: &str) -> Result<&'static [&'static str], String> {
    match target {
        "aarch64-unknown-none-softfloat" => Ok(&[
            "--target=aarch64-unknown-none",
            "-mgeneral-regs-only",
            "-mstrict-align",
        ]),
        "aarch64-unknown-linux-gnu" => Ok(&["--target=aarch64-unknown-linux-gnu", "-fPIC"]),
        "x86_64-unknown-linux-gnu" => Ok(&["--target=x86_64-unknown-linux-gnu", "-fPIC"]),
        other => Err(format!("no compiler flags are recorded for {other}")),
    }
}

/// Runs a tool and returns its output, or what it said when it failed.
pub(crate) fn run(command: &mut Command) -> Result<String, String> {
    let program = command.get_program().to_string_lossy().into_owned();
    let done = command
        .output()
        .map_err(|e| format!("{program}: {e} (`cargo xtask setup` installs the Lean toolchain)"))?;
    let stdout = String::from_utf8_lossy(&done.stdout).into_owned();
    if done.status.success() {
        Ok(stdout)
    } else {
        Err(format!(
            "{program} failed:\n{stdout}{}",
            String::from_utf8_lossy(&done.stderr)
        ))
    }
}
