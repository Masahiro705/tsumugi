#!/usr/bin/env sh
# Run the same checks from any working directory.
set -eu
cd "$(dirname "$0")/.."
lake build
lake env lean scripts/Coverage.lean
lake env leanchecker -v Tsumugi TsumugiTest
