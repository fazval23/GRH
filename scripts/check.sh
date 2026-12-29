#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
mode="${1:-compact}"
case "$mode" in compact|conditional|full) ;; *) echo "Use compact, conditional or full"; exit 2;; esac
python3 scripts/prepare.py
python3 scripts/compact.py
cd .build/grh
lake exe cache get
mkdir -p Audit
cp "$root/Audit/Check.lean" Audit/Check.lean
lake env lean -o Audit/Check.olean Audit/Check.lean
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
if [[ "$mode" == compact ]]; then
  lake env lean --tstack=400000 -o Compact.olean Compact.lean
  lake env lean --tstack=400000 "$root/Audit/Compact.lean"
else
  lake build +NexusZ.Conditional +NexusZ.WindowBound
  lake env lean --tstack=400000 "$root/Audit/Conditional.lean"
  if [[ "$mode" == full ]]; then
    lake build +NexusZ.Full
    lake env lean --tstack=400000 "$root/Audit/Full.lean"
  fi
fi
