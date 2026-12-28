<!-- SPDX-License-Identifier: MIT -->
# Conventions

## Proofs

- No `sorry`, `admit`, `axiom` or `native_decide`. `Cada` builds with warnings
  as errors, and its audit allows only `propext`, `Classical.choice` and
  `Quot.sound`.
- `Cada` imports only `Init` and `Std`.
- Every declaration in `Cada` has a docstring. `autoImplicit` is off.
- A promised statement is restated in `lean/CadaAudit/Surface.lean` in terms a
  reader can check without the library's lemmas. Change it only in a pull request
  that says so. A statement that turns out false is reported, never weakened
  quietly.
- Theorems and definitions follow Lean's own naming: `snake_case` for theorems,
  `lowerCamelCase` for definitions, `UpperCamelCase` for types. Hypotheses start
  with `h`.
- No hard tabs or trailing whitespace; files end with a newline.

## Where a declaration goes

`lean/Cada` and `lean/CadaTable` are laid out in units: one directory for each thing that is
specified (decision D12). Choose the file by what the declaration is:

| File | Holds | May import |
|------|-------|------------|
| `Spec.lean` | types, definitions and predicates that theorems are about | `Spec` |
| `Impl.lean` | code that runs, and only the theorems it needs | `Spec`, `Impl`, `Refinement` |
| `Refinement.lean` | the proof that `Impl` does what `Spec` says, its lemmas, and what other units' code needs to know | `Spec`, `Impl`, `Refinement` |
| `Theorems.lean` | everything else that is proved | anything |

- Leave out a file that would be empty. If a declaration fits none of the four, stop and
  report it.
- A proof about two units is a unit of its own, with `Spec` and `Theorems`.
- A file past about 2,000 lines becomes a directory of the same name. The plain file beside
  it then only imports the parts.
- A definition in `Refinement` or `Theorems` is `noncomputable`.
- Moving a declaration does not change its name.

`lean/CadaAudit/Audit.lean` and `lean/CadaAudit/Compiled.lean` fail on a breach.

## Running cores

See
[`planning/ALLOC_CORES.md`](../planning/ALLOC_CORES.md).

- The code that runs is the Lean core. Never write it again in Rust, and never model
  Rust code by hand in Lean.
- A core allocates nothing, uses machine words, and is total on every input.
- A Rust face is `no_std`, without `alloc` and without external crates,
  dev-dependencies included.
- `unsafe` appears only at calls into the linked core, and in the bare-metal part of
  the test program `cada-image`, which is never part of a product. Every `unsafe` block carries a
  `// SAFETY:` comment.
- A core reaches memory only through `Mem.get` and `Mem.set`, which take a proof that
  the index is in bounds. It uses nothing of Lean's runtime.
- `implemented_by` is not used: it runs other code than the proofs are about.
- Whatever a core takes from outside the model, such as the processor's count of
  trailing zeros, it checks before using.
- Failure is an explicit `Result`. Nothing panics on caller input.

## Generated table

`lean/CadaTable/SizeClass/Impl/Table.lean` is generated from
`tools/size-class-gen/size-classes.json`. Never edit it by hand: edit the JSON and
run `cargo xtask gen`. CI fails on any difference.

## Rust tools

- `rustfmt` and `clippy -D warnings` are gates.
- `xtask` has no dependencies, so it builds before anything is fetched.

## Every file

- Source and configuration files start with an `SPDX-License-Identifier: MIT` header.
- Markdown is linted.
