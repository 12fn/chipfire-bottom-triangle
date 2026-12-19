#!/bin/bash
# Rebuild and check the extension's Lean file from scratch, together with the main development it imports
# (../../lean/ChipFireCore, ChipFireModel, ChipFire). Mathlib comes from the project directory $FC (used read-only).
# Usage: extension/lean/check.sh [quick]   (quick: keep already-built oleans of the three main files)
set -e
D="$(cd "$(dirname "$0")" && pwd)"
M="$(cd "$D/../../lean" && pwd)"
: "${FC:?set FC to a Lean 4.33.1 + Mathlib project directory (one where lake env works)}"
export PATH=$HOME/.elan/bin:$PATH
if [ "$1" != "quick" ]; then rm -rf "$D/olean"; fi
mkdir -p "$D/olean"
echo "forbidden-token scan (expect no lines):"
grep -n -w -E "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque" "$M"/*.lean "$D"/*.lean | grep -v "#print axioms" || true
cd "$FC"
for m in ChipFireCore ChipFireModel ChipFire; do
  if [ "$1" = "quick" ] && [ -f "$D/olean/$m.olean" ]; then continue; fi
  echo "== $m"
  nice lake env bash -c "LEAN_PATH=$D/olean:\$LEAN_PATH lean --root=$M $M/$m.lean -o $D/olean/$m.olean"
done
echo "== ChipFire2"
nice lake env bash -c "LEAN_PATH=$D/olean:\$LEAN_PATH lean --root=$D $D/ChipFire2.lean -o $D/olean/ChipFire2.olean"
