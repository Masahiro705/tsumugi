#!/usr/bin/env sh
# Run the same checks from any working directory.
set -eu
cd "$(dirname "$0")/.."
lake build
lake env lean scripts/Coverage.lean
python3 -B scripts/test_check_docs.py
python3 -B scripts/check_docs.py
lake env leanchecker -v Tsumugi TsumugiTactic TsumugiTest
