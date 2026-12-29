#!/usr/bin/env sh
# Run the same checks from any working directory.
set -eu
cd "$(dirname "$0")/.."
# Snapshot before the exact tests so a toolchain change is diagnosable.
lake build TsumugiTest.Targets
report=$(mktemp .lake/axioms.XXXXXXXX)
trap 'rm -f "$report"' EXIT
if ! lake env lean scripts/AxiomReport.lean > "$report"; then
  cat "$report" >&2
  exit 1
fi
mv "$report" .lake/axioms.tsv
lake build
lake env lean scripts/Coverage.lean
python3 -B scripts/test_check_docs.py
python3 -B scripts/check_docs.py
lake env leanchecker -v Tsumugi TsumugiTactic TsumugiTest
