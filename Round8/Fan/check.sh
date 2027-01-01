#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
for name in Fan TowerChoice Free Obstruction Labels Result Cuts ZeroSets Qf; do
  lean -DwarningAsError=true -o "$tmp/$name.olean" "$name.lean" >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
  cat "$tmp/log"
  if grep -Eq 'sorryAx|warning:|error:' "$tmp/log"; then exit 1; fi
  cat "$tmp/log" >>"$tmp/all"
done
for decl in Fan.Choice.existsFree Fan.diagonal Fan.nonnormal Fan.separates Fan.counterexample Fan.nonnormalQ ZeroSets.clopenIntersection ZeroSets.separator ZeroSets.problem_2_18; do
  grep -Fxq "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/all"
done
for decl in Fan.top Fan.union; do
  grep -Fxq "'$decl' does not depend on any axioms" "$tmp/all"
done
for decl in Fan.inter Fan.base; do
  grep -Fxq "'$decl' depends on axioms: [propext, Quot.sound]" "$tmp/all"
done
