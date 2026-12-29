/- Walk the project constants that occur in declarations and proof terms.
   Skip imported dependencies other than Lib, New, Statements and NexusZ.
   collectAxioms separately includes Mathlib, Lean and all their imports. -/
open Lean
namespace NexusZIIAudit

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

def checkMeanCore (target : Name) (required : List Name) : CoreM Unit := do
  let env ← getEnv
  unless env.contains target do throwError "missing target {target}"
  let forbidden := [`New.nexus_nonvanishing, `New.nexus_prime_remainder,
    `New.IsPolar.nexus_transfer, `New.IsPolar.nexus_integrable, `NexusZ.onLine, `NexusZ.rightOfHalf,
    `New.grh, `New.LFunction_ne_zero_of_primeRemainder_le,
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
  logInfo m!"PASS {target} | local shortcuts excluded | project declarations {used.toArray.size} | required {required} | axioms {axs}"

def checkMean (target : Name) (more : List Name := []) : CoreM Unit := do
  checkMeanCore target (more ++ [`NexusZ.onLineMean, `NexusZ.rightOfHalfMean,
    `New.nexus_nonvanishing_mean, `New.nexus_select_mean,
    `New.exists_entireL_quadTwist_ne_zero, `New.isPolar_primeRemainder,
    `New.primeRemainder, `New.lambdaKResidueClass, `New.IsPolar.nexus_mass_only,
    `New.exists_Ioi_subset_integrableExpSet, `NexusZ.mean_residue_zero,
    `NexusZ.primitive_bound, `NexusZ.laplace_extension, `NexusZ.laplace_primitive,
    `NexusZ.log_energy_zero, `NexusZ.log_energy_finite, `NexusZ.log_energy_limit,
    `NexusZ.log_energy_bound, `NexusZ.radial_shift])
end NexusZIIAudit

#print NexusZ.ArithmeticBound
#check NexusZ.mean_residue_zero
#check NexusZ.onLineMean
#print axioms NexusZ.onLineMean
run_cmd Lean.Elab.Command.liftCoreM do
  NexusZIIAudit.checkMean `NexusZ.onLineMean
  NexusZIIAudit.checkMeanCore `NexusZ.mean_residue_zero [`NexusZ.laplace_primitive, `NexusZ.log_energy_limit]
  NexusAudit.check `NexusZ.discrete_green [`NexusZ.detector, `New.primeRemainder_eq_sum_posPart,
    `NexusZ.LogWindow.integral_atom, `NexusZ.correction]
  NexusAudit.check `NexusZ.discrete_mellin_contradiction [
    `NexusZ.discrete_green, `NexusZ.correction_le, `New.IsPolar.nexus_integrated,
    `NexusZ.projected_energy, `NexusZ.mellin_residue, `NexusZ.mellin_energy_diverges,
    `NexusZ.mellin_kernel_mass]
