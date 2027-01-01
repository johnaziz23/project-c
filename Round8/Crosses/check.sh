#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in Cover Crosses Threshold; do
  lean -DwarningAsError=true -o "$tmp/$name.olean" "$name.lean" >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
  cat "$tmp/log"
  if grep -Eq 'sorryAx|warning:|error:' "$tmp/log"; then exit 1; fi
  cat "$tmp/log" >>"$tmp/all"
done
for decl in Radial.small K4n.three K4n.threshold; do
  grep -Fxq "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/all"
done
grep -Fxq "'Radial.large' depends on axioms: [propext, Quot.sound]" "$tmp/all"
python3 -B verify.py
