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
if ! lake env lean scripts/LinearReport.lean > "$report"; then
  cat "$report" >&2
  exit 1
fi
mv "$report" .lake/linear-inputs.txt
python3 -B scripts/check_linear.py .lake/linear-inputs.txt
lake build
lake env lean scripts/Coverage.lean
# Log timings for comparison. Only correctness affects the result.
lake env lean --run scripts/BenchSylow.lean
python3 -B scripts/test_check_docs.py
python3 -B scripts/check_docs.py
# Each replay task imports its own environment. Cap concurrent replays on
# memory-limited runners while retaining every target and respecting overrides.
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" lake env leanchecker -v Tsumugi TsumugiTactic TsumugiTest
