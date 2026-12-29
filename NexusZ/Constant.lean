import NexusZ.Mean

/-! Explicit dependence of the mean energy on the distance between exponents. -/
open Set MeasureTheory
namespace NexusZ

theorem mean_energy_le {E : ℝ → ℝ} (hm : Measurable E) {ρ : ℂ} {α : ℝ} (ha : 0 < α)
    (hi : IntegrableOn (fun v : ℝ ↦ E v * Real.exp ((1 - α) * v)) (Ioi 0))
    (hgap : α < ρ.re) :
    (∫ t : ℝ in Ioi 0, ‖(primitive E t : ℂ) * Complex.exp (-ρ * t)‖ ^ 2) ≤
       New.weightedMass E α ^ 2 / (2 * (ρ.re - α)) := by
  let M := New.weightedMass E α
  have hneg : 2 * (α - ρ.re) < 0 := by linarith
  have hiA := log_energy_finite (measurable_primitive hm) hgap
    (fun t _ ↦ primitive_bound ha hi t)
  calc
    _ ≤ ∫ t : ℝ in Ioi 0, M ^ 2 * Real.exp (2 * (α - ρ.re) * t) := by
      refine integral_mono_ae hiA ((integrableOn_exp_mul_Ioi hneg 0).const_mul _) ?_
      filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.mul_re,
        Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      calc
        _ ≤ (M * Real.exp (α*t) * Real.exp (-ρ.re*t)) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (primitive_bound ha hi t) (Real.exp_pos _).le) _
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add, mul_pow, sq (Real.exp _), ← Real.exp_add]
          congr 2
          ring
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero,
        show 2 * (α - ρ.re) = -(2 * (ρ.re - α)) by ring, neg_div_neg_eq, ← mul_div_assoc, mul_one]

end NexusZ

#check NexusZ.mean_energy_le
run_cmd Lean.Elab.Command.liftCoreM do
  NexusZIIAudit.checkMeanCore `NexusZ.mean_energy_le
    [`NexusZ.log_energy_finite, `NexusZ.primitive_bound]
