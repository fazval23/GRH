import Compact
import NexusZ.Continuation
import NexusZ.Primitive
import NexusZ.LogEnergy

/-!
# The accumulated DUG mean
Fernando Zavala Zuloaga and ChatGPT, NEXUS-Z II.

The only half-plane input here is the original meromorphic representation
in New.IsPolar. An L¹ estimate supplies the energy of the primitive.
We continue s times its Laplace transform and compare radial residues.
-/

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace NexusZ

theorem measurable_primitive {E : ℝ → ℝ} (hm : Measurable E) : Measurable (primitive E) := by
  have h : Measurable (fun z : ℝ × ℝ ↦ if z.2 < z.1 then E z.2 * Real.exp z.2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hm.comp measurable_snd).mul measurable_snd.exp) measurable_const
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0:ℝ)))).measurable

theorem primitive_bound {E : ℝ → ℝ} {α : ℝ} (ha : 0 < α)
    (hi : IntegrableOn (fun v : ℝ ↦ E v * Real.exp ((1 - α) * v)) (Ioi 0))
    (t : ℝ) : |primitive E t| ≤ New.weightedMass E α * Real.exp (α*t) := by
  rw [← Real.norm_eq_abs, primitive, New.weightedMass, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const _) ?_
  refine Eventually.of_forall fun v ↦ ?_
  split_ifs with h
  · rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [mul_lt_mul_of_pos_left h ha])) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem radial_shift (ρ : ℂ) :
    Tendsto (fun h : ℝ ↦ ρ + (h : ℂ)) (𝓝[>] 0) (𝓝[≠] ρ) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((Complex.continuous_ofReal.tendsto (0:ℝ)).const_add ρ).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simpa using hh.ne'

/-- Energy of the accumulated remainder removes every candidate simple pole.
The lower Mellin statement is derived from the far-right transform, not assumed. -/
theorem mean_residue_zero {E : ℝ → ℝ} {r : ℂ → ℂ} (hp : New.IsPolar E r)
    {α : ℝ} (ha : 0 < α)
    (hi : IntegrableOn (fun v : ℝ ↦ E v * Real.exp ((1 - α) * v)) (Ioi 0))
    {ρ : ℂ} (hρ : α < ρ.re) : r ρ = 0 := by
  obtain ⟨hm, C, Φ, hΦ, _, hfar, hres⟩ := hp
  have hmA := measurable_primitive hm
  have hb : ∀ t : ℝ, 0 < t → |primitive E t| ≤ New.weightedMass E α * Real.exp (α*t) :=
    fun t _ ↦ primitive_bound ha hi t
  obtain ⟨H, hH⟩ := laplace_extension hmA hb
  have heq : Φ =ᶠ[𝓝[≠] ρ] (fun z ↦ z * H z) := by
    apply New.eventuallyEq_of_eq_far_right (a := α) (b := max 2 α) _ _ _ hρ
    · exact fun z _ ↦ hΦ z
    · exact fun z hz ↦ (analyticAt_id.mul (hH z hz).1).meromorphicAt
    · intro s hs
      obtain ⟨hs2, hsa⟩ := max_lt_iff.mp hs
      rw [hfar s hs2, (hH s hsa).2, laplace_primitive hm ha hsa hi]
  have hr := (hres ρ (ha.trans hρ)).comp (radial_shift ρ)
  have hz := log_energy_zero hmA hρ hb
  have hlim := ((radial_shift ρ).mono_right nhdsWithin_le_nhds).mul hz
  rw [mul_zero] at hlim
  refine tendsto_nhds_unique hr (hlim.congr' ?_)
  filter_upwards [(radial_shift ρ).eventually heq, self_mem_nhdsWithin] with h he (hh : 0 < h)
  have hs : α < (ρ + (h : ℂ)).re := by simp; linarith
  dsimp only [Function.comp_apply] at he ⊢
  rw [he, (hH _ hs).2]
  ring

end NexusZ
