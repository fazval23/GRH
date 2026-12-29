import NexusZ.LandauL1

/-!
Logarithmic form of the DUG transfer. The arithmetic identity and the
differential estimate for the window must be supplied by the caller.
The term D covers the error in replacing a continuous centering by a sum.
-/

open Set MeasureTheory Filter

namespace New

noncomputable def weightedMass (E : ℝ → ℝ) (α : ℝ) : ℝ :=
  ∫ v : ℝ in Ioi 0, ‖E v * Real.exp ((1 - α) * v)‖

/-- A frequency envelope gives an energy bound for any probability distribution.
The hypothesis on the identity allows a controlled centering error, including zero. -/
theorem nexus_window_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {α P C D : ℝ} (hP : 0 < P) {E : ℝ → ℝ}
    (hE : IntegrableOn (fun v : ℝ ↦ E v * Real.exp ((1 - α) * v)) (Ioi 0))
    (F : Ω → ℂ) (K : Ω → ℝ → ℂ)
    (hF : AEStronglyMeasurable (fun u ↦ ‖F u‖ ^ 2) ν)
    (hK : ∀ᵐ u ∂ν, ∀ v : ℝ, 0 < v →
      ‖K u v‖ ≤ C * P ^ (α - 1/2) * Real.exp ((1 - α) * v))
    (hID : ∀ᵐ u ∂ν, IntegrableOn (fun v : ℝ ↦ (E v : ℂ) * K u v) (Ioi 0) ∧
      ‖F u - ∫ v : ℝ in Ioi 0, (E v : ℂ) * K u v‖ ≤ D * P ^ (α - 1/2)) :
    Integrable (fun u ↦ ‖F u‖ ^ 2) ν ∧
      (∫ u, ‖F u‖ ^ 2 ∂ν) ≤ (C * weightedMass E α + D) ^ 2 * P ^ (2 * α - 1) := by
  let A := P ^ (α - 1/2)
  let L := (C * weightedMass E α + D) * A
  have hlog : Integrable (fun v : ℝ ↦ E v * Real.exp ((1 - α) * v))
      (volume.restrict (Ioi 0)) := hE
  have hmajor : Integrable (fun v : ℝ ↦ (C * A) * ‖E v * Real.exp ((1 - α) * v)‖)
      (volume.restrict (Ioi 0)) := hlog.norm.const_mul (C * A)
  have hpoint : ∀ᵐ u ∂ν, ‖F u‖ ≤ L := by
    filter_upwards [hK, hID] with u hu hi
    let J := ∫ v : ℝ in Ioi 0, (E v : ℂ) * K u v
    have hj : ‖J‖ ≤ C * A * weightedMass E α := by
      unfold weightedMass J
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le hmajor ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        ‖E v‖ * ‖K u v‖ ≤ ‖E v‖ * (C * A * Real.exp ((1 - α) * v)) :=
          mul_le_mul_of_nonneg_left (hu v hv) (norm_nonneg _)
        _ = _ := by ring
    calc
      ‖F u‖ = ‖(F u - J) + J‖ := by rw [sub_add_cancel]
      _ ≤ ‖F u - J‖ + ‖J‖ := norm_add_le _ _
      _ ≤ D * A + C * A * weightedMass E α := add_le_add hi.2 hj
      _ = L := by unfold L; ring
  have hsq : ∀ᵐ u ∂ν, ‖F u‖ ^ 2 ≤ L ^ 2 := by
    filter_upwards [hpoint] with u hu
    exact pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hconst : Integrable (fun _ : Ω ↦ L ^ 2) ν := integrable_const _
  have hInt : Integrable (fun u ↦ ‖F u‖ ^ 2) ν := by
    refine hconst.mono' hF ?_
    filter_upwards [hsq] with u hu
    change ‖‖F u‖ ^ 2‖ ≤ L ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hu
  refine ⟨hInt, ?_⟩
  calc
    (∫ u, ‖F u‖ ^ 2 ∂ν) ≤ ∫ _ : Ω, L ^ 2 ∂ν := integral_mono_ae hInt hconst hsq
    _ = L ^ 2 := by simp
    _ = _ := by
      have hp : A ^ 2 = P ^ (2 * α - 1) := by
        rw [show 2 * α - 1 = (α - 1/2) * ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_mul_natCast hP.le]
      rw [show L = (C * weightedMass E α + D) * A from rfl, mul_pow, hp]

/-- Compose the signed real-axis argument with the window estimate. -/
theorem IsPolar.nexus_window_transfer {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {α P C D : ℝ} (hP : 0 < P) {E : ℝ → ℝ}
    {r : ℂ → ℂ} (h : IsPolar E r) {a : ℝ} (ha : 0 < a) (hα : a < α)
    (hr : ∀ x : ℝ, a < x → 0 ≤ (r x).re)
    (hE : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((a - 1) * v))
    (F : Ω → ℂ) (K : Ω → ℝ → ℂ)
    (hF : AEStronglyMeasurable (fun u ↦ ‖F u‖ ^ 2) ν)
    (hK : ∀ᵐ u ∂ν, ∀ v : ℝ, 0 < v →
      ‖K u v‖ ≤ C * P ^ (α - 1/2) * Real.exp ((1 - α) * v))
    (hID : ∀ᵐ u ∂ν, IntegrableOn (fun v : ℝ ↦ (E v : ℂ) * K u v) (Ioi 0) ∧
      ‖F u - ∫ v : ℝ in Ioi 0, (E v : ℂ) * K u v‖ ≤ D * P ^ (α - 1/2)) :
    Integrable (fun u ↦ ‖F u‖ ^ 2) ν ∧
      (∫ u, ‖F u‖ ^ 2 ∂ν) ≤ (C * weightedMass E α + D) ^ 2 * P ^ (2 * α - 1) :=
  nexus_window_bound ν hP (h.nexus_integrable ha hr hE hα) F K hF hK hID

end New
