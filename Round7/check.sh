#!/bin/sh
# Standalone check with the repository's pinned Lean. No Lake or Mathlib required.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in Midpoint Zugzwang Paired Local Tape Geometry Preserve Expand Refine Control Scale Step Lacunary; do
  echo "Checking $name.lean"
  lean -o "$tmp/$name.olean" "$name.lean" >"$tmp/current" 2>&1 || { cat "$tmp/current"; exit 1; }
  cat "$tmp/current"
  if grep -Eq 'sorryAx|warning:|error:' "$tmp/current"; then exit 1; fi
  cat "$tmp/current" >>"$tmp/results"
done
grep 'depends on axioms:' "$tmp/results" >"$tmp/actual"
diff -u axioms.txt "$tmp/actual"
echo 'All three proofs compiled and the axiom reports matched.'
