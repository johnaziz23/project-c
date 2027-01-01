#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in Triangle Graph; do
  lean -DwarningAsError=true -o "$tmp/$name.olean" "$name.lean" >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
  cat "$tmp/log"
  if grep -Eq 'sorryAx|warning:|error:' "$tmp/log"; then exit 1; fi
  cat "$tmp/log" >>"$tmp/all"
done
for decl in Triangle.classification Clique.independence Clique.collapse Clique.classification; do
  grep -Fxq "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/all"
done
python3 -B check.py
