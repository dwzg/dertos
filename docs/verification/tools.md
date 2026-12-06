# Tools

All tools are open source and free (ADR 0006). Versions are pinned; change
one only deliberately, in its own change, and re-run `cargo xtask ci`.

| Tool | Version | Pinned in |
|---|---|---|
| Rust (stable) | 1.100.0 | `rust-toolchain.toml` |
| Rust (nightly, for Miri only) | any recent | not pinned |
| Lean 4 | 4.36.0 | `proofs/lean-toolchain` |
| Aeneas | commit `7d2dc3990a5947c7769da8ef5e16c028fc49b592` | `proofs/lakefile.toml` and the checkout below |
| Charon | commit `e24d723784bbaf54f33165d3b50ef1fe056de168` | Aeneas's `charon-pin` |
| Mathlib | 4.36.0 | follows Aeneas |
| Kani | 0.68.0 (CBMC 6.11.0) | this file |
| QEMU | 11.1.4 | this file |

The Aeneas tool and the Aeneas Lean library must be the same commit. When
updating, change both and regenerate with `cargo xtask extract`.

## TL;DR

The exact version of every tool and how to install it. All of them are free and open source. A version changes only on purpose, followed by a full run of the checks.

## ELI5

The list of what is in our toolbox, down to the model number, so that anyone can build the same thing and get the same result.

## Installation (macOS with Homebrew)

```sh
# Rust: https://rustup.rs, then inside the repository the pinned toolchain
# and targets install themselves. Miri needs a nightly:
rustup toolchain install nightly --profile minimal --component miri --component rust-src

# Lean, QEMU, and what Aeneas needs to build
brew install elan-init qemu opam make pkgconf

# Kani
cargo install --locked kani-verifier --version 0.68.0
cargo kani setup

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
