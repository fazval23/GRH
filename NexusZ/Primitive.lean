import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# NEXUS-Z II · Laplace transform of the primitive in logarithmic scale

The half-plane margin gives an integrable product majorant on the region
0 < v < t. In particular the Fubini step does not assume a spectral identity.
-/

open Set MeasureTheory

namespace NexusZ

noncomputable def primitive (E : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ v : ℝ in Ioi 0, if v < t then E v * Real.exp v else 0

/-- Integrating the remainder once in the original scale divides its
Laplace transform in logarithmic coordinates by the spectral parameter. -/
theorem laplace_primitive {E : ℝ → ℝ} {s : ℂ} {α : ℝ}
    (hm : Measurable E) (ha : 0 < α) (hs : α < s.re)
    (hi : IntegrableOn (fun v : ℝ ↦ E v * Real.exp ((1 - α) * v)) (Ioi 0)) :
    (∫ v : ℝ in Ioi 0, (E v : ℂ) * Complex.exp ((1 - s) * v)) =
      s * ∫ t : ℝ in Ioi 0, (primitive E t : ℂ) * Complex.exp (-s * t) := by
  let K (v t : ℝ) : ℂ :=
    ((if v < t then E v * Real.exp v else 0 : ℝ) : ℂ) * Complex.exp (-s * t)
  have hK : Measurable (Function.uncurry K) := by
    have hh : Measurable (fun z : ℝ × ℝ ↦ if z.1 < z.2 then E z.1 * Real.exp z.1 else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
    exact (Complex.continuous_ofReal.measurable.comp hh).mul (by fun_prop)
  have hiK : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    have ht := integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0
    refine (hi.norm.mul_prod ht).mono' hK.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall ?_
    rintro ⟨v,t⟩
    simp only [Function.uncurry, K]
    by_cases hvt : v < t
    · rw [ite_eq_left hvt, norm_mul, Complex.norm_real, norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      nlinarith [mul_lt_mul_of_pos_left hvt ha]
    · rw [ite_eq_right hvt, Complex.ofReal_zero, zero_mul, norm_zero]
      exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have swap : (∫ v : ℝ in Ioi 0, ∫ t : ℝ in Ioi 0, K v t) =
      ∫ t : ℝ in Ioi 0, (primitive E t : ℂ) * Complex.exp (-s * t) := by
    rw [integral_integral_swap hiK]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t ↦ by
      simp only [K, primitive, integral_mul_const, integral_complex_ofReal]
  rw [← swap, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
  have hs0 : 0 < s.re := ha.trans hs
  have hsne : s ≠ 0 := by
    intro h
    simp [h] at hs0
  have hident : K v = (Ioi v).indicator
      (fun t : ℝ ↦ ((E v * Real.exp v : ℝ) : ℂ) * Complex.exp (-s * t)) := by
    ext t
    by_cases h : v < t <;> simp [K, Set.indicator, h]
  rw [hident, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
    sup_eq_right.mpr hv.le, integral_const_mul, integral_exp_mul_complex_Ioi
      (show (-s).re < 0 by simpa using hs0), Complex.ofReal_mul, Complex.ofReal_exp,
    show (1 - s) * (v : ℂ) = v + -s * v by ring, Complex.exp_add]
  field_simp

end NexusZ
