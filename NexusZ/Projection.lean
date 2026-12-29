import Mathlib

/-!
NEXUS-Z II. A bounded complex test on the frequency space projects the
integrated DUG energy to the scalar energy used by the Mellin obstruction.
The oscillation exp(-i γ log P) belongs to the projection, not to its weight.
-/
open Set MeasureTheory Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace NexusZ

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

def project (V F : Ω → ℂ) : ℂ := ∫ u, F u * conj (V u) ∂ν

/-- Multiplying by twice the norm of the projection lets us apply
Young's inequality without dividing by a possibly zero norm. -/
theorem project_sq {V F : Ω → ℂ} {B : ℝ} (hv : ∀ᵐ u ∂ν, ‖V u‖ ≤ B)
    (hi : Integrable (fun u ↦ ‖F u‖ ^ 2) ν) :
    ‖project ν V F‖ ^ 2 ≤ B ^ 2 * ∫ u, ‖F u‖ ^ 2 ∂ν := by
  let X := ‖project ν V F‖
  have hx : 0 ≤ X := norm_nonneg _
  have hy : 2 * X * X ≤ ∫ u, X ^ 2 + B ^ 2 * ‖F u‖ ^ 2 ∂ν := by
    calc
      2 * X * X = ‖((2*X : ℝ) : ℂ) * project ν V F‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ _ := by
        unfold project
        rw [← integral_const_mul]
        refine norm_integral_le_of_norm_le ((integrable_const _).add (hi.const_mul _)) ?_
        filter_upwards [hv] with u hu
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          RCLike.norm_conj]
        calc
          2 * X * (‖F u‖ * ‖V u‖) ≤ 2 * X * (‖F u‖ * B) := by gcongr
          _ ≤ X ^ 2 + B ^ 2 * ‖F u‖ ^ 2 := by nlinarith [sq_nonneg (X - B * ‖F u‖)]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul] at hy
  have hc : (∫ _ : Ω, X ^ 2 ∂ν) = X ^ 2 := by simp
  rw [hc] at hy
  change X ^ 2 ≤ _
  nlinarith

def normalized (ρ : ℂ) (V : Ω → ℂ) (F : ℝ → Ω → ℂ) (P : ℝ) : ℂ :=
  project ν V (F P) * Complex.exp (-Complex.I * ρ.im * (Real.log P : ℂ)) *
    ((P ^ (-ρ.re) : ℝ) : ℂ)

omit [IsProbabilityMeasure ν] in
theorem norm_normalized_sq (ρ : ℂ) (V : Ω → ℂ) (F : ℝ → Ω → ℂ) {P : ℝ} (hp : 0 < P) :
    ‖normalized ν ρ V F P‖ ^ 2 = ‖project ν V (F P)‖ ^ 2 * P ^ (-2 * ρ.re) := by
  have he : ‖Complex.exp (-Complex.I * ρ.im * (Real.log P : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  rw [normalized, norm_mul, norm_mul, he, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), mul_pow,
    ← Real.rpow_mul_natCast hp.le]
  push_cast
  ring_nf

theorem projected_energy {V : Ω → ℂ} {F : ℝ → Ω → ℂ} {B : ℝ} (ρ : ℂ)
    (hv : ∀ᵐ u ∂ν, ‖V u‖ ≤ B)
    (hi : ∀ P : ℝ, 2 < P → Integrable (fun u ↦ ‖F P u‖ ^ 2) ν)
    (hmeas : AEStronglyMeasurable (fun P ↦ ‖normalized ν ρ V F P‖ ^ 2)
      (volume.restrict (Ioi 2)))
    (he : IntegrableOn (fun P : ℝ ↦ (∫ u, ‖F P u‖ ^ 2 ∂ν) * P ^ (-2 * ρ.re)) (Ioi 2)) :
    IntegrableOn (fun P ↦ ‖normalized ν ρ V F P‖ ^ 2) (Ioi 2) := by
  refine (he.const_mul (B ^ 2)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with P (hp : 2 < P)
  have ht : 0 < P := by linarith
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_normalized_sq ν ρ V F ht, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (project_sq ν hv (hi P hp)) (Real.rpow_nonneg ht.le _)

end NexusZ
