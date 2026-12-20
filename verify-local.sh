#!/bin/bash
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
cd "$(dirname "$0")"
if [[ -x ../.lean-tools/elan/bin/lean ]]; then
  source ./env.sh
fi
lean --version
lake --version
report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake build ProjectC 2>&1 | tee "$report"
if grep -Eq 'sorryAx|declaration uses .sorry.' "$report"; then
  exit 1
fi
grep "depends on axioms:" "$report" | sed "s/^.*'ProjectC\./'ProjectC./" | LC_ALL=C sort | diff -u axioms.txt -
lake env lean CheckRainio.lean
lake env lean CheckOEIS.lean
lake env lean CheckDigits.lean
lake env leanchecker --verbose ProjectC
echo "Project C kernel replay and axiom audit passed."
sh Trio/check.sh
