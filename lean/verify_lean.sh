#!/usr/bin/env bash
set -euo pipefail

LEAN_BIN="${LEAN_BIN:-lean}"
DIR="$(cd "$(dirname "$0")" && pwd)"

echo "Using Lean: $("$LEAN_BIN" --version)"

echo "[1/3] Verifying ErdosStraus712.lean..."
"$LEAN_BIN" "$DIR/ErdosStraus712.lean"

echo "[2/3] Verifying ErdosStrausMsplitSub712.lean..."
"$LEAN_BIN" "$DIR/ErdosStrausMsplitSub712.lean"

echo "[3/3] Verifying ErdosStrausSub47Lcm.lean..."
"$LEAN_BIN" "$DIR/ErdosStrausSub47Lcm.lean"

echo "ALL THREE STANDALONE LEAN 4 PROOFS VERIFIED WITH EXIT CODE 0."
