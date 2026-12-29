#!/usr/bin/env bash
# Build negative fixtures in an isolated file with only Lean's metaprogramming library.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
tmp=$(mktemp -d .build/mean-negative.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
{
  echo 'import Lean'
  sed -n '1,/^end NexusZIIAudit$/p' Audit/Energy.lean
  cat <<'LEAN'
namespace New
theorem grh : True := True.intro
theorem IsPolar.nexus_transfer : True := True.intro
end New
theorem badMain : True := New.grh
theorem oldRoute : True := New.IsPolar.nexus_transfer
theorem shortcut : True := oldRoute
axiom newAssumption : False
theorem unchecked : False := newAssumption
run_cmd Lean.Elab.Command.liftCoreM do
  NexusZIIAudit.checkMeanCore `badMain []
run_cmd Lean.Elab.Command.liftCoreM do
  NexusZIIAudit.checkMeanCore `shortcut []
run_cmd Lean.Elab.Command.liftCoreM do
  NexusZIIAudit.checkMeanCore `unchecked []
run_cmd Lean.Elab.Command.liftCoreM do
  NexusZIIAudit.checkMeanCore `True.intro [`NexusZ.log_energy_limit]
LEAN
} >"$tmp/reject.lean"
if lean "$tmp/reject.lean" >"$tmp/log" 2>&1; then
  echo "Expected the negative fixtures to fail" >&2
  exit 1
fi
for msg in 'prohibited dependency New.grh' 'prohibited dependency New.IsPolar.nexus_transfer' \
    'unexpected axiom newAssumption' 'expected dependency absent NexusZ.log_energy_limit'; do
  grep -Fq "$msg" "$tmp/log" || { cat "$tmp/log"; exit 1; }
  echo "PASS rejection | $msg"
done
