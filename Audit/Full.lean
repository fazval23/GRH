import NexusZ.Full
import Audit.Check
#print axioms NexusZ.dirichlet
run_cmd Lean.Elab.Command.liftCoreM do
  NexusAudit.check `NexusZ.dirichlet [`NexusZ.onLine, `New.nexus_nonvanishing,
    `New.nexus_prime_remainder, `New.IsPolar.nexus_transfer, `New.exists_Ioi_subset_integrableExpSet,
    `New.exists_entireL_quadTwist_ne_zero, `New.isPolar_primeRemainder,
    `New.eventually_primeRemainder_le_rpow, `New.star_inequality]
