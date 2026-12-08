#!/bin/sh
# Checks the proofs with Lean. Run after `lake build` in proofs/.
# check.sh            every file, each after the files that it imports
# check.sh MC/Rv32    one file (its imports must have been checked before)
# DERTOS_JOBS=n       n files at once
# MC_OVER=dir         with one file: a directory in place of lean/. The file
#                     is read from there if it is there, and what Lean made
#                     of the files is read from there and written there
#                     (tools/trial.py).
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
export PATH="$HOME/.elan/bin:$PATH"
cd "$HERE/../../proofs"
LIBS=$(lake env printenv LEAN_PATH)
# The version of Lean is the one of the proofs, also outside their folder.
ELAN_TOOLCHAIN=$(cat lean-toolchain)
export ELAN_TOOLCHAIN
cd "$HERE/lean"
if [ -n "$1" ]; then
  over=${MC_OVER:-$HERE/lean}
  root=$HERE/lean
  if [ -f "$over/$1.lean" ]; then root=$over; fi
  mkdir -p "$over/build/$(dirname "$1")"
  LEAN_PATH="$LIBS:$over/build" \
    exec lean --root="$root" -o "$over/build/$1.olean" "$root/$1.lean"
fi
# The order is what the files import: a rule for `make` from each import.
mkdir -p build
{
  printf 'build/%%.olean: %%.lean\n'
  printf '\t@mkdir -p $(@D); lean --root=. -o $@ $< > $@.out 2>&1; s=$$?; cat $@.out; rm $@.out; exit $$s\n'
  for file in $(find MC -name '*.lean' | sort); do
    echo "all: build/${file%.lean}.olean"
    sed -n 's|^import MC\.\(.*\)$|\1|p' "$file" | tr . / |
      sed "s|.*|build/${file%.lean}.olean: build/MC/&.olean|"
  done
} > build/rules.mk
LEAN_PATH="$LIBS:$HERE/lean/build" make -s -B -j"${DERTOS_JOBS:-1}" -f build/rules.mk all
