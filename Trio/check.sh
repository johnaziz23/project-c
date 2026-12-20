#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for mod in Binary Nine Cube; do
  lean -o "$out/$mod.olean" "$mod.lean" > "$out/$mod.log" || { cat "$out/$mod.log"; exit 1; }
  cat "$out/$mod.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$mod.log"; then exit 1; fi
  LEAN_PATH="$out" leanchecker --verbose "$mod"
done
echo 'All three modules passed kernel replay.'
