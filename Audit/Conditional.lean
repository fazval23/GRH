import Audit.Check
import NexusZ.Conditional
import NexusZ.WindowBound
-- audit start
#check NexusZ.ArithmeticBound
#print NexusZ.ArithmeticBound
#check NexusZ.onLine
#check New.IsPolar.nexus_transfer
#check New.nexus_window_bound
#print axioms New.IsPolar.nexus_transfer
#print axioms New.nexus_window_bound
#print axioms New.nexus_prime_remainder
#print axioms NexusZ.onLine
run_cmd Lean.Elab.Command.liftCoreM do
  NexusAudit.check `NexusZ.onLine [`New.nexus_nonvanishing, `New.nexus_prime_remainder,
    `New.IsPolar.nexus_transfer, `New.exists_Ioi_subset_integrableExpSet,
    `New.exists_entireL_quadTwist_ne_zero, `New.isPolar_primeRemainder]
  NexusAudit.check `New.nexus_window_bound [`New.weightedMass]
  NexusAudit.check `New.IsPolar.nexus_window_transfer [`New.IsPolar.nexus_transfer,
    `New.nexus_window_bound, `New.exists_Ioi_subset_integrableExpSet]
