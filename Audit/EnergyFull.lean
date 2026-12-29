namespace NexusZ
theorem dirichletMean : DirichletLZerosOnLine := by
  apply onLineMean
  intro Q _ hQ d _ hd ε hε
  exact New.eventually_primeRemainder_le_rpow hQ hd hε
end NexusZ
#print axioms NexusZ.dirichletMean
run_cmd Lean.Elab.Command.liftCoreM do
  NexusZIIAudit.checkMean `NexusZ.dirichletMean
    [`New.eventually_primeRemainder_le_rpow, `New.star_inequality]
