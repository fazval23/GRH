import NexusZ.Discrete
import NexusZ.Projection
import NexusZ.Mellin
import Audit.Integrated

/-!
# Original compact windows

The explicit Green formula and the variation estimate discharge the identity
and discretization error in the integrated bound. Unlike the separate mean
argument, this result takes the window-specific transform formula as input.
-/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace NexusZ

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]
  (N : ℝ → ℕ) (H G L : ℝ → Ω → ℝ → ℂ)

def signal (P : ℝ) (u : Ω) : ℂ := detector d q (N P) (H P u)

theorem discrete_mellin_contradiction {a α C D B : ℝ} {ρ : ℂ}
    {r : ℂ → ℂ} (hp : New.IsPolar (fun v : ℝ ↦ New.primeRemainder d q (Real.exp v)) r)
    (ha : 0 < a) (haα : a < α) (hgap : α < ρ.re)
    (hr : ∀ x : ℝ, a < x → 0 ≤ (r x).re)
    (hE : ∀ᶠ v : ℝ in atTop, New.primeRemainder d q (Real.exp v) ≤ Real.exp ((a-1)*v))
    (hw : ∀ P : ℝ, 2 < P → ∀ᵐ u ∂ν, LogWindow (N P) (H P u) (G P u) (L P u))
    (hk : ∀ P : ℝ, 2 < P → ∀ᵐ u ∂ν, ∀ v : ℝ, 0 < v →
      ‖kernel q (L P u) v‖ ≤ C * P ^ (α-1/2) * Real.exp ((1-α)*v))
    (hv : ∀ P : ℝ, 2 < P → ∀ᵐ u ∂ν,
      (∫ v : ℝ in Ioi 0, Real.exp (-v) * ‖G P u v‖) ≤ D * P ^ (α-1/2))
    (hf : ∀ P : ℝ, 2 < P →
      AEStronglyMeasurable (fun u ↦ ‖signal d q N H P u‖ ^ 2) ν)
    (he : AEStronglyMeasurable
      (fun P : ℝ ↦ (∫ u, ‖signal d q N H P u‖ ^ 2 ∂ν) * P ^ (-2 * ρ.re))
      (volume.restrict (Ioi 2)))
    (V : Ω → ℂ) (hb : ∀ᵐ u ∂ν, ‖V u‖ ≤ B)
    (hm : AEStronglyMeasurable (fun P ↦ ‖normalized ν ρ V (signal d q N H) P‖ ^ 2)
      (volume.restrict (Ioi 2)))
    {A W J : ℝ → ℂ} {b w c : ℂ}
    (hID : ∀ᶠ h : ℝ in 𝓝[>] 0, mellinTail (normalized ν ρ V (signal d q N H)) h =
      A h * W h - J h)
    (hA : Tendsto (fun h : ℝ ↦ (h : ℂ) * A h) (𝓝[>] 0) (𝓝 b))
    (hW : Tendsto W (𝓝[>] 0) (𝓝 w)) (hJ : Tendsto J (𝓝[>] 0) (𝓝 c))
    (hb0 : b ≠ 0) (hw0 : w ≠ 0) : False := by
  let K := fun P u ↦ kernel q (L P u)
  let E := fun v : ℝ ↦ New.primeRemainder d q (Real.exp v)
  let F := signal d q N H
  have hid : ∀ P : ℝ, 2 < P → ∀ᵐ u ∂ν,
      IntegrableOn (fun v : ℝ ↦ (E v : ℂ) * K P u v) (Ioi 0) ∧
      ‖F P u - ∫ v : ℝ in Ioi 0, (E v : ℂ) * K P u v‖ ≤ D * P ^ (α - 1/2) := by
    intro P hP
    filter_upwards [hw P hP, hv P hP] with u hu ht
    obtain ⟨hi, hgreen⟩ := discrete_green d q hu
    exact ⟨hi, (congrArg norm hgreen).le.trans ((correction_le hu).trans ht)⟩
  have hupper := hp.nexus_integrated ν ha haα hgap hr hE F K hf hk hid he
  have hfreq (P : ℝ) (hP : 2 < P) : Integrable (fun u ↦ ‖F P u‖ ^ 2) ν :=
    (hp.nexus_window_transfer ν (by linarith : 0 < P) ha haα hr hE (F P) (K P)
      (hf P hP) (hk P hP) (hid P hP)).1
  exact mellin_energy_diverges (mul_ne_zero hb0 hw0) (mellin_residue hID hA hW hJ)
    (projected_energy ν ρ hb hfreq hm hupper)

end NexusZ
