# Tools

All tools are open source and free (ADR 0006). Versions are pinned; change
one only deliberately, in its own change, and re-run `cargo xtask ci`.
What a fault of each tool can do, and what to repeat when one changes:
`tool-qualification.md`.

## TL;DR

The exact version of every tool and how to install it. All of them are free and open source. A version changes only on purpose, followed by a full run of the checks.

## ELI5

The list of what is in our toolbox, down to the model number, so that anyone can build the same thing and get the same result.

## Versions

| Tool | Version | Pinned in |
|---|---|---|
| Rust (stable) | 1.100.0 | `rust-toolchain.toml` |
| Rust (nightly) | `nightly-2026-12-06` | `xtask/src/main.rs`; runs Miri only |
| Rust (Ferrocene's) | 1.97.0 | `xtask/src/main.rs`; the Rust of Ferrocene 26.08, builds the Arm programs once more (ADR 0033) |
| Lean 4 | 4.36.0 | `proofs/lean-toolchain` |
| Aeneas | commit `7d2dc3990a5947c7769da8ef5e16c028fc49b592` | `proofs/lakefile.toml` and the checkout below |
| Charon | commit `e24d723784bbaf54f33165d3b50ef1fe056de168` | Aeneas's `charon-pin` |
| Mathlib | 4.36.0 | follows Aeneas |
| Kani | 0.68.0 (CBMC 6.11.0) | this file |
| QEMU | 11.1.4 | this file |
| cargo-deny | 0.22.3 | this file |
| cargo-llvm-cov | 0.9.4 | this file |
| cargo-mutants | 27.1.0 | this file |
| probe-rs | 0.32.0 | this file; needed only with the board on the desk |

The Aeneas tool and the Aeneas Lean library must be the same commit. When
updating, change both and regenerate with `cargo xtask extract`.

`cargo xtask tools` compares this table with the pin files and with what is
installed, and fails on any difference. It also fails when a setting of
the compiler that `compiler.md` rests on is changed: optimisation for size,
the program as one unit, overflow checks on (`[profile.release]` in
`Cargo.toml`) and no jump tables (`.cargo/config.toml`).

`cargo xtask compiler` (the compiler's own tests and those of `core`,
`compiler.md`) is not part of `ci`, and runs on Linux only. It needs a C++
compiler, CMake, Ninja, Make, Python 3, clang with `llvm-ar`, the headers
of GLib, `curl` and `sha256sum`, in no particular version: they build the
compiler that is tested and what its tests run on, not anything that
ships. It fetches by itself, and compares with a SHA-256 in
`xtask/src/twins.rs`, the source of QEMU in the version of the table,
whose user mode it builds, and of the C library musl 1.2.5.

`cargo xtask hoisted` uses `llc`, which comes with the pinned Rust
(`llvm-tools`).

## Installation (macOS with Homebrew)

```sh
# Rust: https://rustup.rs, then inside the repository the pinned toolchain
# and targets install themselves. Miri needs a nightly:
rustup toolchain install nightly-2026-12-06 --profile minimal --component miri --component rust-src
# The Rust of Ferrocene, for `cargo xtask qualifiable`:
rustup toolchain install 1.97.0 --profile minimal --target thumbv8m.main-none-eabi --target thumbv7em-none-eabi

# Lean, QEMU, and what Aeneas needs to build
brew install elan-init qemu opam make pkgconf

# Kani
cargo install --locked kani-verifier --version 0.68.0
cargo kani setup

# Dependency policy, test coverage, mutation testing
cargo install --locked cargo-deny --version 0.22.3
cargo install --locked cargo-llvm-cov --version 0.9.4
cargo install --locked cargo-mutants --version 27.1.0

# Only with the board on the desk (`cargo xtask board`, ADR 0032)
cargo install --locked probe-rs-tools --version 0.32.0

# Aeneas and Charon, built from source
mkdir -p ~/.local/share/dertos-tools && cd ~/.local/share/dertos-tools
git clone https://github.com/AeneasVerif/aeneas && cd aeneas
git checkout 7d2dc3990a5947c7769da8ef5e16c028fc49b592
opam init --bare --no-setup
opam switch create dertos-aeneas ocaml-base-compiler.5.3.0
eval "$(opam env --switch=dertos-aeneas --set-switch)"
opam install ./src --deps-only
export PATH="/opt/homebrew/opt/make/libexec/gnubin:$PATH"   # GNU Make as `make`
make setup-charon || true          # clones and builds Charon; its OCaml part needs the next line
opam install ./charon --deps-only
make

# Lean dependencies (downloads Mathlib's prebuilt cache)
cd <repository>/proofs && lake exe cache get && lake build
```

`cargo xtask` looks for Aeneas and Charon in `~/.local/share/dertos-tools`;
set `DERTOS_TOOLS` to use another location.
