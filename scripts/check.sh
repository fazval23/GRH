#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
mode="${1:-compact}"
case "$mode" in compact|conditional|full) ;; *) echo "Use compact, conditional or full"; exit 2;; esac
python3 scripts/prepare.py
python3 scripts/compact.py
sha256sum -c Audit/compact.sha256
if [[ "$mode" != conditional ]]; then
  python3 scripts/energy.py "$mode"
  sha256sum -c "Audit/energy-$mode.sha256"
fi
cd .build/grh
lake exe cache get
if [[ "$mode" == compact ]]; then
  lake env lean --tstack=400000 -o Compact.olean Compact.lean
  LEAN_PATH="$PWD:${LEAN_PATH:-}" lake env lean --tstack=400000 -o Energy.olean Energy.lean
  exit 0
fi
mkdir -p Audit
cp "$root/Audit/Check.lean" Audit/Check.lean
lake env lean -o Audit/Check.olean Audit/Check.lean
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lake build +NexusZ.Conditional +NexusZ.WindowBound
lake env lean --tstack=400000 "$root/Audit/Conditional.lean"
if [[ "$mode" == full ]]; then
    lake build +NexusZ.Full
    lake env lean --tstack=400000 "$root/Audit/Full.lean"
    lake env lean --tstack=400000 -o EnergyFull.olean Energy.lean
fi
