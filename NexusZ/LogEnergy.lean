import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# NEXUS-Z II · Energy of the accumulated detector on logarithmic scales

The estimate on A gives a square-integrable signal on the critical line
of the candidate pole. Only this energy is used in the residue argument.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace NexusZ

/-- Energy at the candidate pole is integrable for every strict growth gap. -/
theorem log_energy_finite {A : ℝ → ℝ} {ρ : ℂ} {α M : ℝ}
    (hA : Measurable A) (ha : α < ρ.re)
    (hbound : ∀ t : ℝ, 0 < t → |A t| ≤ M * Real.exp (α*t)) :
    IntegrableOn (fun t : ℝ ↦ ‖(A t : ℂ) * Complex.exp (-ρ * t)‖ ^ 2) (Ioi 0) := by
  have hmajor := (integrableOn_exp_mul_Ioi
    (by linarith : 2 * (α - ρ.re) < 0) 0).const_mul (M ^ 2)
  refine hmajor.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  calc
    _ ≤ (M * Real.exp (α*t) * Real.exp (-ρ.re*t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (hbound t ht) (Real.exp_pos _).le) _
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, mul_pow, sq (Real.exp _), ← Real.exp_add]
      congr 2
      ring

/-- Pointwise Young inequality for the exponentially damped signal. -/
private theorem log_young {h : ℝ} (hh : 0 < h) (t : ℝ) (z : ℂ) :
    ‖(h : ℂ) * (z * Complex.exp (-(h : ℂ) * t))‖ ≤
      Real.sqrt h / 2 * (‖z‖ ^ 2 + h * Real.exp ((-2*h)*t)) := by
  have hs : Real.exp (-h*t) ^ 2 = Real.exp ((-2*h)*t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le,
    Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, ← hs]
  have hsq := mul_nonneg (Real.sqrt_nonneg h)
    (sq_nonneg (‖z‖ - Real.sqrt h * Real.exp (-h*t)))
  rw [sub_sq, mul_pow, Real.sq_sqrt hh.le] at hsq
  have heq : Real.sqrt h * (2 * ‖z‖ * (Real.sqrt h * Real.exp (-h*t))) =
      2 * h * (‖z‖ * Real.exp (-h*t)) := by
    rw [show Real.sqrt h * (2 * ‖z‖ * (Real.sqrt h * Real.exp (-h*t))) =
      2 * (Real.sqrt h) ^ 2 * (‖z‖ * Real.exp (-h*t)) by ring, Real.sq_sqrt hh.le]
  rw [mul_add, mul_sub, heq] at hsq
  linarith

/-- The squared damping kernel has exact mass 1/(2h). -/
theorem log_energy_bound {f : ℝ → ℂ}
    (hE : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Ioi 0)) {h : ℝ} (hh : 0 < h) :
    ‖(h : ℂ) * ∫ t : ℝ in Ioi 0, f t * Complex.exp (-(h : ℂ) * t)‖ ≤
      Real.sqrt h / 2 * ((∫ t : ℝ in Ioi 0, ‖f t‖ ^ 2) + 1/2) := by
  have hk := integrableOn_exp_mul_Ioi (by linarith : -2*h < 0) 0
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ t : ℝ in Ioi 0, Real.sqrt h / 2 * (‖f t‖ ^ 2 + h * Real.exp ((-2*h)*t)) := by
      refine norm_integral_le_of_norm_le ((hE.add (hk.const_mul h)).const_mul _) ?_
      exact Eventually.of_forall fun t ↦ log_young hh t (f t)
    _ = _ := by
      rw [integral_const_mul, integral_add hE (hk.const_mul h), integral_const_mul,
        integral_exp_mul_Ioi (by linarith : -2*h < 0), mul_zero, Real.exp_zero,
        show h * (-1 / (-2*h)) = 1/2 by field_simp]

/-- Pure energy argument. There is no growth hypothesis on the signal here. -/
theorem log_energy_limit {f : ℝ → ℂ}
    (hE : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Ioi 0)) :
    Tendsto (fun h : ℝ ↦ (h : ℂ) * ∫ t : ℝ in Ioi 0, f t * Complex.exp (-(h : ℂ) * t))
      (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi (0:ℝ))).tendsto
  have hb := (hs.div_const 2).mul_const ((∫ t : ℝ in Ioi 0, ‖f t‖ ^ 2) + 1/2)
  rw [zero_div, zero_mul] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact log_energy_bound hE hh

/-- A finite-energy accumulated detector cannot have a nonzero radial residue. -/
theorem log_energy_zero {A : ℝ → ℝ} {ρ : ℂ} {α M : ℝ}
    (hA : Measurable A) (ha : α < ρ.re)
    (hbound : ∀ t : ℝ, 0 < t → |A t| ≤ M * Real.exp (α*t)) :
    Tendsto (fun h : ℝ ↦ (h : ℂ) * ∫ t : ℝ in Ioi 0,
      (A t : ℂ) * Complex.exp (-(ρ + (h : ℂ)) * t)) (𝓝[>] 0) (𝓝 0) := by
  refine (log_energy_limit (f := fun t : ℝ ↦ (A t : ℂ) * Complex.exp (-ρ * t))
    (log_energy_finite hA ha hbound)).congr' ?_
  refine Eventually.of_forall fun h ↦ ?_
  simp only [neg_add, add_mul, Complex.exp_add, mul_assoc]

end NexusZ
