import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A signed Laplace transform on an open half-plane. -/

open Set MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace NexusZ

private theorem laplace_pos {A : ℝ → ℝ} {α M : ℝ} (hA : Measurable A)
    (hb : ∀ t : ℝ, 0 < t → |A t| ≤ M * Real.exp (α*t)) :
    ∃ H : ℂ → ℂ, ∀ s : ℂ, α < s.re → AnalyticAt ℂ H s ∧
      IntegrableOn (fun t : ℝ ↦ (((A t).toNNReal : ℝ) : ℂ) * Complex.exp (-s*t)) (Ioi 0) ∧
      H s = ∫ t : ℝ in Ioi 0, (((A t).toNNReal : ℝ) : ℂ) * Complex.exp (-s*t) := by
  let μ := (volume.restrict (Ioi (0:ℝ))).withDensity (fun t ↦ (A t).toNNReal)
  let X : ℝ → ℝ := fun t ↦ -t
  have hi (s : ℂ) (hs : α < s.re) :
      IntegrableOn (fun t : ℝ ↦ (((A t).toNNReal : ℝ) : ℂ) * Complex.exp (-s*t)) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).const_mul M).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hle : ((A t).toNNReal : ℝ) ≤ M * Real.exp (α*t) :=
      (Real.coe_toNNReal_le _).trans (hb t ht)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    calc
      _ ≤ M * Real.exp (α*t) * Real.exp (-s.re*t) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have heq (s : ℂ) : (fun t : ℝ ↦ (A t).toNNReal • Complex.exp (s * X t)) =
      (fun t : ℝ ↦ (((A t).toNNReal : ℝ) : ℂ) * Complex.exp (-s*t)) := by
    funext t
    simp [X, NNReal.smul_def]
  have hsub : Ioi α ⊆ interior (integrableExpSet X μ) := by
    refine interior_maximal ?_ isOpen_Ioi
    intro x hx
    have h : Integrable (fun t ↦ Complex.exp ((x : ℂ) * X t)) μ := by
      refine (integrable_withDensity_iff_integrable_smul (by fun_prop)).2 ?_
      rw [heq (x : ℂ)]
      exact hi x hx
    change Integrable (fun t ↦ Real.exp (x * X t)) μ
    simpa [Complex.norm_exp] using h.norm
  refine ⟨complexMGF X μ, fun s hs ↦ ⟨analyticAt_complexMGF (hsub hs), hi s hs, ?_⟩⟩
  unfold complexMGF μ
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  exact integral_congr_ae (Filter.Eventually.of_forall (congrFun (heq s)))

theorem laplace_extension {A : ℝ → ℝ} {α M : ℝ} (hA : Measurable A)
    (hb : ∀ t : ℝ, 0 < t → |A t| ≤ M * Real.exp (α*t)) :
    ∃ H : ℂ → ℂ, ∀ s : ℂ, α < s.re → AnalyticAt ℂ H s ∧
      H s = ∫ t : ℝ in Ioi 0, (A t : ℂ) * Complex.exp (-s*t) := by
  obtain ⟨H, h⟩ := laplace_pos hA hb
  obtain ⟨G, g⟩ := laplace_pos (A := fun t ↦ -A t) (M := M) (α := α)
    hA.neg (fun t ht ↦ by simpa using hb t ht)
  refine ⟨fun s ↦ H s - G s, ?_⟩
  intro s hs
  obtain ⟨ha, hi, he⟩ := h s hs
  obtain ⟨ga, gi, ge⟩ := g s hs
  refine ⟨ha.sub ga, ?_⟩
  dsimp only
  rw [he, ge, ← integral_sub hi gi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [← sub_mul]
  have hd : ((A t).toNNReal : ℝ) - ((-A t).toNNReal : ℝ) = A t := by
    simp only [Real.coe_toNNReal']
    rcases le_total 0 (A t) with hpos | hneg
    · rw [max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos), sub_zero]
    · rw [max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg), zero_sub, neg_neg]
  rw [← Complex.ofReal_sub, hd]
end NexusZ
