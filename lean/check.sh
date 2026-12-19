#!/bin/bash
# Rebuild and check the whole Lean development from scratch. Mathlib comes from the project directory $FC (used read-only).
set -e
D="$(cd "$(dirname "$0")" && pwd)"
: "${FC:?set FC to a Lean 4.33.1 + Mathlib project directory (one where lake env works)}"
export PATH=$HOME/.elan/bin:$PATH
rm -rf "$D/olean"; mkdir -p "$D/olean"
echo "forbidden-token scan (expect no lines):"
grep -n -w -E "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque" "$D"/*.lean | grep -v "#print axioms" || true
cd "$FC"
for m in ChipFireCore ChipFireModel ChipFire; do
  echo "== $m"
  nice lake env bash -c "LEAN_PATH=$D/olean:\$LEAN_PATH lean --root=$D $D/$m.lean -o $D/olean/$m.olean"
done
echo "== Sanity"
nice lake env bash -c "LEAN_PATH=$D/olean:\$LEAN_PATH lean --root=$D $D/Sanity.lean"
