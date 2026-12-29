/-
NEXUS-Z I. Modified portions of lsernau/grh-lean, 72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/Lib/Analytic/Landau.lean. Apache-2.0, see LICENSE.
Changes: retain the positive density and derive integrability from the real abscissa,
without calling the zero-residue or prime-remainder criteria.
-/
import Lib.Analytic.Landau

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

namespace New

variable {E : ℝ → ℝ}

/-- On a strictly smaller half-plane the weighted remainder is integrable in log scale.
The only sign assumption on the residues is made on the real axis. -/
lemma IsPolar.nexus_transfer {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re) (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v))
    : (∀ α : ℝ, β < α →
      IntegrableOn (fun v : ℝ ↦ E v * Real.exp ((1 - α) * v)) (Ioi 0)) ∧
      ∀ ρ : ℂ, β < ρ.re → ‖r ρ‖ ^ 2 = 0 := by
  obtain ⟨hE, C, Φ, hΦ, hE_growth, Φ_eq, Φ_res⟩ := h
  obtain ⟨K, hK⟩ := exists_mul_exp_le hE_growth hβ hE_le
  let density (v : ℝ) : ℝ := K * Real.exp (β * v) - E v * Real.exp v
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (density v).toNNReal
  have hμ (s : ℂ) (hs : β + 2 < s.re) :
      s.re ∈ integrableExpSet (fun v : ℝ ↦ -|v|) μ ∧
      complexMGF (fun v : ℝ ↦ -|v|) μ s =
        K / (s - β) - ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v) := by
    have hsβ : (β - s).re < 0 := by grind [sub_re, ofReal_re]
    have int_exp : Integrable (fun v : ℝ ↦ K * cexp ((β - s) * v)) (volume.restrict (Ioi 0)) :=
      (integrableOn_exp_mul_complex_Ioi hsβ 0).const_mul K
    have int_E := integrableOn_laplace_of_abs_le hE hE_growth (s := s) (by linarith)
    have integrand_eq :
        (fun v : ℝ ↦ K * cexp ((β - s) * v) - E v * cexp ((1 - s) * v)) =ᵐ[volume.restrict (Ioi 0)]
          fun v : ℝ ↦ (density v).toNNReal • cexp (s * (-|v| : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      rw [NNReal.smul_def, Real.coe_toNNReal (density v) (sub_nonneg.2 (hK v hv))]
      simp [density, abs_of_pos hv, sub_mul, Complex.exp_sub, Complex.exp_neg, field]
    have int_μ : Integrable (fun v : ℝ ↦ cexp (s * (-|v| : ℝ))) μ :=
      (integrable_withDensity_iff_integrable_smul (by fun_prop)).2
        ((int_exp.sub int_E).congr integrand_eq)
    refine ⟨int_μ.norm.congr (by simp [norm_exp]), ?_⟩
    calc
      complexMGF (fun v : ℝ ↦ -|v|) μ s
          = ∫ v : ℝ in Ioi 0, (density v).toNNReal • cexp (s * (-|v| : ℝ)) :=
        integral_withDensity_eq_integral_smul (by fun_prop) _
      _ = ∫ v : ℝ in Ioi 0, (K * cexp ((β - s) * v) - E v * cexp ((1 - s) * v)) :=
        (integral_congr_ae integrand_eq).symm
      _ = _ := by
        rw [integral_sub int_exp int_E, integral_const_mul, integral_exp_mul_complex_Ioi hsβ,
          ← neg_sub s, neg_div_neg_eq]
        simp [div_eq_mul_inv]
  -- `S` is the set of real points where `F` converges.
  let S : Set ℝ := integrableExpSet (fun v ↦ -|v|) μ
  let F : ℂ → ℂ := complexMGF (fun v ↦ -|v|) μ
  let Ψ (s : ℂ) : ℂ := K / (s - β) - Φ s
  have far_right (s : ℂ) (hs : β + 2 < s.re) : Ψ s = F s := by
    simp [Ψ, F, hμ s hs, Φ_eq s (by linarith)]
  have Ψ_res (ρ : ℂ) (hρ : β < ρ.re) : Tendsto (fun z ↦ (z - ρ) * Ψ z) (𝓝[≠] ρ) (𝓝 (-r ρ)) := by
    have hK : ContinuousAt (fun s : ℂ ↦ K / (s - β)) ρ := by
      fun_prop (disch := exact sub_ne_zero.2 fun h_eq ↦ by simp [h_eq] at hρ)
    simpa [Ψ, mul_sub] using (tendsto_sub_mul_of_continuousAt hK).sub (Φ_res ρ (hβ.trans hρ))
  have bdd : BddAbove Sᶜ := ⟨β + 2, fun x hx ↦ le_of_not_gt fun hlt ↦ hx (hμ x hlt).1⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, IsLUB (insert β Sᶜ) a := Real.exists_isLUB (by simp) (bdd.insert β)
  have Ioi_subset : Ioi a ⊆ interior S := interior_maximal
    (fun x hx ↦ of_not_not fun hxS ↦ hx.not_ge (ha.1 (mem_insert_of_mem β hxS))) isOpen_Ioi
  have F_analytic {ρ : ℂ} (hρ : a < ρ.re) : AnalyticAt ℂ F ρ :=
    analyticAt_complexMGF (Ioi_subset hρ)
  have Ψ_eq {ρ : ℂ} (hρ : a < ρ.re) : Ψ =ᶠ[𝓝[≠] ρ] F := eventuallyEq_of_eq_far_right
    (fun z _ ↦ by fun_prop) (fun z hz ↦ (F_analytic hz).meromorphicAt) far_right hρ
  obtain hbaEq | hβa : β = a ∨ β < a := (ha.1 (mem_insert β Sᶜ)).eq_or_lt
  · subst a
    constructor
    · intro α hα
      have hweight : Integrable (fun v : ℝ ↦ Real.exp (α * -|v|)) μ :=
        (show α ∈ S from interior_subset (Ioi_subset hα))
      have hdensity : Integrable (fun v : ℝ ↦ (density v).toNNReal • Real.exp (α * -|v|))
          (volume.restrict (Ioi 0)) :=
        (integrable_withDensity_iff_integrable_smul (by fun_prop)).1 hweight
      have hexp : Integrable (fun v : ℝ ↦ K * Real.exp ((β - α) * v))
          (volume.restrict (Ioi 0)) :=
        (integrableOn_exp_mul_Ioi (sub_neg.mpr hα) 0).const_mul K
      refine (hexp.sub hdensity).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      simp only [Pi.sub_apply, NNReal.smul_def, Real.coe_toNNReal (density v) (sub_nonneg.2 (hK v hv)),
        smul_eq_mul, abs_of_pos hv]
      simp only [density, sub_mul, one_mul, mul_neg, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
      ring
    · intro ρ hρ
      have hKc : ContinuousAt (fun s : ℂ ↦ K / (s - β)) ρ := by
        fun_prop (disch := exact sub_ne_zero.2 fun heq ↦ by simp [heq] at hρ)
      let G (z : ℂ) := K / (z - β) - F z
      have hc : ContinuousAt G ρ := hKc.sub (F_analytic hρ).continuousAt
      have hagree : Φ =ᶠ[𝓝[≠] ρ] G := by
        filter_upwards [Ψ_eq hρ] with z hz
        change (K : ℂ) / (z - β) - Φ z = F z at hz
        change Φ z = (K : ℂ) / (z - β) - F z
        rw [← hz, sub_sub_cancel]
      let energy (z : ℂ) : ℝ := ‖(z - ρ) * Φ z‖ ^ 2
      have hres : Tendsto energy (𝓝[≠] ρ) (𝓝 (‖r ρ‖ ^ 2)) :=
        (Φ_res ρ (hβ.trans hρ)).norm.pow 2
      have hzero : Tendsto (fun z : ℂ ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 0) :=
        (tendsto_sub_mul_of_continuousAt hc).congr' hagree.symm.mul_left
      have hflat : Tendsto energy (𝓝[≠] ρ) (𝓝 0) := by
        simpa [energy] using hzero.norm.pow 2
      exact tendsto_nhds_unique hres hflat
  · have res_nonpos : (-r a).re ≤ 0 := by simpa using hr a hβa
    obtain ⟨b, hba, hb⟩ : ∃ b : ℝ, b < a ∧ Ioi b ⊆ S :=
      exists_Ioi_subset_integrableExpSet (by fun_prop) (by simp) Ioi_subset (Ψ := Ψ) (by fun_prop)
        (fun x hx ↦ Ψ_eq hx) res_nonpos (Ψ_res a hβa)
    -- By the choice of `a`, some `σ ∉ S` lies to the right of `β` and `b`.
    obtain ⟨σ, hσ, hσ_gt, -⟩ : ∃ σ ∈ insert β Sᶜ, max β b < σ ∧ σ ≤ a :=
      ha.exists_between (max_lt hβa hba)
    obtain ⟨hβσ, hbσ⟩ : β < σ ∧ b < σ := max_lt_iff.mp hσ_gt
    exact absurd (hb hbσ) (hσ.resolve_left hβσ.ne')

lemma IsPolar.nexus_integrable {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re) (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v))
    {α : ℝ} (hα : β < α) :
    IntegrableOn (fun v : ℝ ↦ E v * Real.exp ((1 - α) * v)) (Ioi 0) :=
  (h.nexus_transfer hβ hr hE_le).1 α hα

end New
