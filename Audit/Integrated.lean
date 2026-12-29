import Compact

/- Integrability at the candidate zero. After absorbing dP/P into dP, the
   weight is P^(-2β). The test kernel includes the Jacobian in log scale. -/
open Set MeasureTheory Filter

namespace New

theorem IsPolar.nexus_integrated {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {α β C D : ℝ} {E : ℝ → ℝ}
    {r : ℂ → ℂ} (h : IsPolar E r) {a : ℝ} (ha : 0 < a) (hα : a < α) (hg : α < β)
    (hr : ∀ x : ℝ, a < x → 0 ≤ (r x).re)
    (hE : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((a - 1) * v))
    (F : ℝ → Ω → ℂ) (K : ℝ → Ω → ℝ → ℂ)
    (hF : ∀ P : ℝ, 2 < P → AEStronglyMeasurable (fun u ↦ ‖F P u‖ ^ 2) ν)
    (hK : ∀ P : ℝ, 2 < P → ∀ᵐ u ∂ν, ∀ v : ℝ, 0 < v →
      ‖K P u v‖ ≤ C * P ^ (α - 1/2) * Real.exp ((1 - α) * v))
    (hID : ∀ P : ℝ, 2 < P → ∀ᵐ u ∂ν,
        IntegrableOn (fun v : ℝ ↦ (E v : ℂ) * K P u v) (Ioi 0) ∧
        ‖F P u - ∫ v : ℝ in Ioi 0, (E v : ℂ) * K P u v‖ ≤ D * P ^ (α - 1/2))
    (hmeas : AEStronglyMeasurable
        (fun P : ℝ ↦ (∫ u, ‖F P u‖ ^ 2 ∂ν) * P ^ (-2 * β)) (volume.restrict (Ioi 2))) :
    IntegrableOn (fun P : ℝ ↦ (∫ u, ‖F P u‖ ^ 2 ∂ν) * P ^ (-2 * β)) (Ioi 2) := by
  let B := (C * weightedMass E α + D) ^ 2
  have hm : IntegrableOn (fun P : ℝ ↦ B * P ^ (2 * α - 1 + -2 * β)) (Ioi 2) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : 2 * α - 1 + -2 * β < -1)
      (by norm_num : (0 : ℝ) < 2)).const_mul B
  refine hm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with P (hP : 2 < P)
  have hp : 0 < P := by linarith
  have hb := (h.nexus_window_transfer ν hp ha hα hr hE (F P) (K P)
    (hF P hP) (hK P hP) (hID P hP)).2
  have hq : 0 ≤ ∫ u, ‖F P u‖ ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  change ‖(∫ u, ‖F P u‖ ^ 2 ∂ν) * P ^ (-2 * β)‖ ≤ B * P ^ (2 * α - 1 + -2 * β)
  rw [Real.norm_of_nonneg (mul_nonneg hq (Real.rpow_nonneg hp.le _)),
    Real.rpow_add hp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le _)

end New

#check New.IsPolar.nexus_integrated
#print axioms New.IsPolar.nexus_integrated
run_cmd Lean.Elab.Command.liftCoreM do
  NexusAudit.check `New.IsPolar.nexus_integrated [`New.IsPolar.nexus_window_transfer,
    `New.nexus_window_bound, `New.IsPolar.nexus_transfer, `New.exists_Ioi_subset_integrableExpSet]
