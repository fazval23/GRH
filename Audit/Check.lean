import Lean

/- Walk the project constants that occur in declarations and proof terms.
   Skip imported dependencies other than Lib, New, Statements and NexusZ.
   collectAxioms separately includes Mathlib, Lean and all their imports. -/
open Lean
namespace NexusAudit

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some k =>
    let m := env.header.moduleNames[k.toNat]!
    [`New, `Lib, `Statements, `NexusZ, `Compact].any (·.isPrefixOf m)

private partial def visit (env : Environment) (n : Name) (seen : NameSet) : NameSet :=
  if seen.contains n || !inProject env n then seen
  else
    let seen := seen.insert n
    match env.find? n with
    | none => seen
    | some d => d.getUsedConstantsAsSet.foldl (fun s c => visit env c s) seen

def check (target : Name) (required : List Name) : CoreM Unit := do
  let env ← getEnv
  unless env.contains target do throwError "missing target {target}"
  let forbidden := [`New.grh, `New.LFunction_ne_zero_of_primeRemainder_le,
    `New.IsPolar.landau, `LFunction_ne_zero_of_half_lt_re, `LFunction_eq_zero_re,
    `LFunction_eq_zero_re_of_isPrimitive, `riemannHypothesis, `riemannZeta_eq_zero_re]
  let used := visit env target {}
  for n in forbidden do
    if used.contains n then throwError "prohibited dependency {n}"
  for n in required do
    unless used.contains n do throwError "expected dependency absent {n}"
  let axs ← collectAxioms target
  for ax in axs do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"PASS {target} | project declarations {used.toArray.size} | required {required} | axioms {axs}"
end NexusAudit
