#!/usr/bin/env bash
# Negative tests run in an isolated Lean process. No imports from this file into any proof.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
tmp=$(mktemp -d .build/test.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
cp Audit/Check.lean "$tmp/negative.lean"
cat >> "$tmp/negative.lean" <<'LEAN'
namespace New
theorem grh : True := True.intro
end New
theorem audited : True := New.grh
run_cmd Lean.Elab.Command.liftCoreM do
  NexusAudit.check `audited []
axiom dummyInput : False
theorem invalid : False := dummyInput
run_cmd Lean.Elab.Command.liftCoreM do
  NexusAudit.check `invalid []
run_cmd Lean.Elab.Command.liftCoreM do
  NexusAudit.check `True.intro [`missing]
LEAN
if lean "$tmp/negative.lean" >"$tmp/messages" 2>&1; then
  echo "Audit accepted a negative control" >&2
  exit 1
fi
for msg in 'prohibited dependency New.grh' 'unexpected axiom dummyInput' 'expected dependency absent missing'; do
  grep -F "$msg" "$tmp/messages" >/dev/null || { cat "$tmp/messages"; exit 1; }
  echo "PASS rejection | $msg"
done
