import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# NEXUS-Z II · Mellin obstruction at the energy boundary

The normalized projection `f P` includes P^(-β) and the phase P^(-iγ).
The remaining Mellin weight relative to dP is P^(-1/2-h). Its square
has mass 2^(-2h)/(2h) on (2,∞). Scaled Young's inequality controls the
approach from the right without assuming a rightmost zero.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace NexusZ

noncomputable def mellinTail (f : ℝ → ℂ) (h : ℝ) : ℂ :=
  ∫ P : ℝ in Ioi 2, f P * ((P ^ (-1/2 - h) : ℝ) : ℂ)

/-- The exact mass of the squared kernel in the normalization used below. -/
theorem mellin_kernel_mass {h : ℝ} (hh : 0 < h) :
    h * (∫ P : ℝ in Ioi 2, P ^ (-1 - 2*h)) = (2 : ℝ) ^ (-2*h) / 2 := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -1 - 2*h < -1) (by norm_num : (0:ℝ) < 2),
    show -1 - 2*h + 1 = -2*h by ring]
  field_simp

private theorem scaled_young {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (z : ℂ) :
    ‖(h : ℂ) * (z * ((t ^ (-1/2 - h) : ℝ) : ℂ))‖ ≤
      Real.sqrt h / 2 * (‖z‖ ^ 2 + h * t ^ (-1 - 2*h)) := by
  have hs : (t ^ (-1/2 - h)) ^ 2 = t ^ (-1 - 2*h) := by
    rw [← Real.rpow_mul_natCast ht.le]
    congr 1
    push_cast
    ring
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hh.le, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), ← hs]
  have hsq := mul_nonneg (Real.sqrt_nonneg h)
    (sq_nonneg (‖z‖ - Real.sqrt h * t ^ (-1/2-h)))
  rw [sub_sq, mul_pow, Real.sq_sqrt hh.le] at hsq
  have heq : Real.sqrt h * (2 * ‖z‖ * (Real.sqrt h * t ^ (-1/2-h))) =
      2 * h * (‖z‖ * t ^ (-1/2-h)) := by
    rw [show Real.sqrt h * (2 * ‖z‖ * (Real.sqrt h * t ^ (-1/2-h))) =
      2 * (Real.sqrt h) ^ 2 * (‖z‖ * t ^ (-1/2-h)) by ring, Real.sq_sqrt hh.le]
  rw [mul_add, mul_sub, heq] at hsq
  linarith

/-- With the standard measurability assumption these tails are honest
Bochner integrals at every positive distance from the boundary. -/
theorem mellinTail_integrable {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 2)))
    (hE : IntegrableOn (fun P ↦ ‖f P‖ ^ 2) (Ioi 2)) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun P : ℝ ↦ f P * ((P ^ (-1/2-h) : ℝ) : ℂ)) (Ioi 2) := by
  have hk := integrableOn_Ioi_rpow_of_lt (by linarith : -1 - 2*h < -1)
    (by norm_num : (0:ℝ) < 2)
  have hm : Measurable (fun P : ℝ ↦ ((P ^ (-1/2-h) : ℝ) : ℂ)) := by fun_prop
  have hne : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  refine (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hne) _).mp ?_
  refine ((hE.add (hk.const_mul h)).const_mul (Real.sqrt h / 2)).mono'
    (aestronglyMeasurable_const.mul (hf.mul hm.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t)
  exact scaled_young hh (by linarith) _

/-- A quantitative bound for the scaled Mellin tail. -/
theorem mellin_energy_bound {f : ℝ → ℂ}
    (hE : IntegrableOn (fun P ↦ ‖f P‖ ^ 2) (Ioi 2)) {h : ℝ} (hh : 0 < h) :
    ‖(h : ℂ) * mellinTail f h‖ ≤
      Real.sqrt h / 2 * ((∫ P : ℝ in Ioi 2, ‖f P‖ ^ 2) + 1/2) := by
  have hk := integrableOn_Ioi_rpow_of_lt (by linarith : -1 - 2*h < -1)
    (by norm_num : (0:ℝ) < 2)
  unfold mellinTail
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ P : ℝ in Ioi 2, Real.sqrt h / 2 * (‖f P‖ ^ 2 + h * P ^ (-1 - 2*h)) := by
      refine norm_integral_le_of_norm_le ((hE.add (hk.const_mul h)).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t)
      exact scaled_young hh (by linarith) _
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hE (hk.const_mul h), integral_const_mul,
        mellin_kernel_mass hh]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos
          (by norm_num) (by linarith)) (by norm_num))) (by positivity)

/-- A finite critical energy forces the radial residue to vanish. -/
theorem mellin_energy_zero {f : ℝ → ℂ}
    (hE : IntegrableOn (fun P ↦ ‖f P‖ ^ 2) (Ioi 2)) :
    Tendsto (fun h : ℝ ↦ (h : ℂ) * mellinTail f h) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi (0:ℝ))).tendsto
  have hb := (hs.div_const 2).mul_const ((∫ P : ℝ in Ioi 2, ‖f P‖ ^ 2) + 1/2)
  rw [zero_div, zero_mul] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact mellin_energy_bound hE hh

/-- Transfer the pole after projection. The limiting coefficient `w` is the
window response, and `J` collects the contribution from bounded scales. -/
theorem mellin_residue {f : ℝ → ℂ} {A W J : ℝ → ℂ} {r w c : ℂ}
    (hID : ∀ᶠ h : ℝ in 𝓝[>] 0, mellinTail f h = A h * W h - J h)
    (hA : Tendsto (fun h : ℝ ↦ (h : ℂ) * A h) (𝓝[>] 0) (𝓝 r))
    (hW : Tendsto W (𝓝[>] 0) (𝓝 w))
    (hJ : Tendsto J (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun h : ℝ ↦ (h : ℂ) * mellinTail f h) (𝓝[>] 0) (𝓝 (r * w)) := by
  have hz : Tendsto (fun h : ℝ ↦ (h : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi (0:ℝ))).tendsto
  have ht := (hA.mul hW).sub (hz.mul hJ)
  rw [zero_mul, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hID] with h heq
  simp only [heq, mul_sub, mul_assoc]

/-- A nonzero radial residue rules out finite critical energy. -/
theorem mellin_energy_diverges {f : ℝ → ℂ} {r : ℂ} (hr : r ≠ 0)
    (hpole : Tendsto (fun h : ℝ ↦ (h : ℂ) * mellinTail f h) (𝓝[>] 0) (𝓝 r)) :
    ¬ IntegrableOn (fun P ↦ ‖f P‖ ^ 2) (Ioi 2) :=
  fun hE ↦ hr (tendsto_nhds_unique hpole (mellin_energy_zero hE))

end NexusZ
