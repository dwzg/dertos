#!/bin/sh
# Checks the proofs with Lean. Run after `lake build` in proofs/.
# check.sh            every file, in order
# check.sh MC/Rv32    one file (its imports must have been checked before)
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
export PATH="$HOME/.elan/bin:$PATH"
cd "$HERE/../../proofs"
LIBS=$(lake env printenv LEAN_PATH)
one() {
  mkdir -p "$HERE/lean/build/$(dirname "$1")"
  LEAN_PATH="$LIBS:$HERE/lean/build" lean --root="$HERE/lean" -o "$HERE/lean/build/$1.olean" "$HERE/lean/$1.lean"
}
if [ -n "$1" ]; then one "$1"; exit; fi
one MC/Machine
one MC/Rv32
for image in Rust ClangC ClangCpp GccCpp GccC Kernel KernelSet KernelFault KernelMemset KernelStarted KernelMemcmp KernelMemcpy KernelGet KernelSaved; do one MC/Image/${image}Bytes; one MC/Image/$image; done
one MC/Proof/Rust
one MC/Proof/GccCpp
one MC/Proof/GccC
one MC/Proof/Clang
one MC/Proof/Kernel
one MC/Proof/Layout
one MC/Proof/KernelSet
one MC/Proof/KernelFault
one MC/Proof/KernelMemset
one MC/Proof/KernelStarted
one MC/Proof/KernelMemcmp
one MC/Proof/KernelMemcpy
one MC/Proof/KernelGet
one MC/Proof/KernelSaved
