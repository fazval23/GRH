import NexusZ.Conditional
import NexusZ.Input

namespace NexusZ
theorem arithmetic : ArithmeticBound := by
  intro Q _ hQ d _ hd ε hε
  exact New.eventually_primeRemainder_le_rpow hQ hd hε

theorem dirichlet : DirichletLZerosOnLine := onLine arithmetic
end NexusZ
