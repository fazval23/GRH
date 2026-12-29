/-
NEXUS-Z II. Modified from the twist selection and residue calculations of
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/New/Reduction/Zeros/Criterion.lean. Apache-2.0, see LICENSE.
Changes: stop at L¹ on a selected twist, then invoke the accumulated mean.
-/
import NexusZ.RealAbscissa
import NexusZ.Mean
import NexusZ.Conditional
import Lib.Analytic.QuadraticTwist
import New.Reduction.Zeros.PrimeError

open Complex Filter Nat Real Set MeasureTheory Topology

namespace New

/-- The selected twist gives only weighted mass and the original multiplicities. -/
theorem nexus_select_mean {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ}
    (hd₀_mod : d₀ % 8 = 7) (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (h_bound : ∀ d : Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
      ∀ᶠ x : ℝ in atTop, primeRemainder d q₀ x ≤ x ^ (β - 1))
    (ρ : ℂ) :
    ∃ (d : Primes) (r : ℂ → ℂ), (d : ℕ) ≡ d₀ [MOD q₀] ∧
      IsPolar (fun v : ℝ ↦ primeRemainder d q₀ v.exp) r ∧
      (∀ s : ℂ, β < s.re → |s.im| ≤ |ρ.im| →
        r s = ((∑ χ : DirichletCharacter ℂ q₀, analyticOrderNatAt (entireL χ) s : ℕ) : ℂ) /
          φ q₀ / (s * (1 - s))) ∧
      ∀ α : ℝ, β < α → IntegrableOn
        (fun v : ℝ ↦ primeRemainder d q₀ v.exp * Real.exp ((1 - α) * v)) (Ioi 0) := by
  have h_mod (d : Primes) (hd : ((d : ℕ) : ZMod q₀) = d₀) : (d : ℕ) ≡ d₀ [MOD q₀] :=
    (ZMod.natCast_eq_natCast_iff d d₀ q₀).1 hd
  have h_class (d : Primes) (hd : ((d : ℕ) : ZMod q₀) = d₀) : (d : ℕ) % 8 = 7 ∧ q₀.Coprime d := by
    have h_mod_eight : (d : ℕ) % 8 = d₀ % 8 := (h_mod d hd).of_dvd hq₀
    exact ⟨h_mod_eight.trans hd₀_mod, Coprime.symm ((h_mod d hd).gcd_eq.trans hd₀_cop)⟩
  obtain ⟨d, hd, h_twist⟩ : ∃ d : Primes, ((d : ℕ) : ZMod q₀) = d₀ ∧
      ∀ (χ : DirichletCharacter ℂ q₀) (s : ℂ),
        β ≤ re s → |im s| ≤ |ρ.im| → entireL (quadTwist χ d) s ≠ 0 :=
    exists_entireL_quadTwist_ne_zero |ρ.im| hβ ((ZMod.isUnit_iff_coprime d₀ q₀).2 hd₀_cop) h_class
  obtain ⟨hd_mod, hd_cop⟩ := h_class d hd
  let n (s : ℂ) : ℕ := ∑ χ : DirichletCharacter ℂ q₀, analyticOrderNatAt (entireL χ) s
  obtain ⟨r, h_polar, hr⟩ : ∃ r : ℂ → ℂ, IsPolar (fun v : ℝ ↦ primeRemainder d q₀ v.exp) r ∧
      ∀ s : ℂ, β < s.re → |s.im| ≤ |ρ.im| → r s = n s / φ q₀ / (s * (1 - s)) := by
    refine ⟨_, isPolar_primeRemainder hd_mod hd_cop, fun s h_re h_im ↦ ?_⟩
    have h_twist_order (χ : DirichletCharacter ℂ q₀) :
        analyticOrderNatAt (entireL (quadTwist χ d)) s = 0 :=
      (analyticOrderNatAt_entireL_eq_zero_iff (quadTwist χ d) s).2 (h_twist χ s h_re.le h_im)
    simp [n, h_twist_order]
  -- `x (1 - x) ≥ 0` for `0 ≤ x ≤ 1`, and there is no zero at `x ≥ 1`.
  have h_nonneg (x : ℝ) (hx : β < x) : 0 ≤ (r x).re := by
    have h_real : r x = (n x / φ q₀ / (x * (1 - x)) : ℝ) := by simpa using hr x hx (by simp)
    rw [h_real, ofReal_re]
    obtain hx_le | hx_ge : x ≤ 1 ∨ 1 ≤ x := le_total x 1
    · have h_denom : 0 ≤ x * (1 - x) := mul_nonneg (by linarith) (sub_nonneg.2 hx_le)
      positivity
    · have hn : n x = 0 := Finset.sum_eq_zero fun χ _ ↦
        (analyticOrderNatAt_entireL_eq_zero_iff χ x).2 (entireL_ne_zero χ hx_ge)
      simp [hn]
  have h_exp : ∀ᶠ v : ℝ in atTop, primeRemainder d q₀ v.exp ≤ Real.exp ((β - 1) * v) := by
    filter_upwards [tendsto_exp_atTop.eventually (h_bound d (h_mod d hd))] with v hv
    rwa [mul_comm, exp_mul]
  exact ⟨d, r, h_mod d hd, h_polar, hr,
    h_polar.nexus_mass_only (by linarith) h_nonneg h_exp⟩


/-- For a character of the enlarged level, the mean forces zero multiplicity. -/
theorem nexus_nonvanishing_mean {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ}
    (hd₀_mod : d₀ % 8 = 7) (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (h_bound : ∀ d : Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
      ∀ᶠ x : ℝ in atTop, primeRemainder d q₀ x ≤ x ^ (β - 1))
    (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    ψ.LFunction ρ ≠ 0 := by
  obtain ⟨d, r, _, hp, hr, hmass⟩ :=
    nexus_select_mean hq₀ hd₀_mod hd₀_cop hβ h_bound ρ
  obtain ⟨α, ha, hgap⟩ := exists_between hρ_re
  have hres : r ρ = 0 :=
    NexusZ.mean_residue_zero hp (by linarith : 0 < α) (hmass α ha) hgap
  let n (s : ℂ) : ℕ := ∑ χ : DirichletCharacter ℂ q₀, analyticOrderNatAt (entireL χ) s
  have hcount_res : (n ρ : ℂ) / φ q₀ / (ρ * (1 - ρ)) = 0 :=
    (hr ρ hρ_re le_rfl).symm.trans hres
  have hρ_ne_zero : ρ ≠ 0 := ne_zero_of_re_pos (by linarith)
  have h_count : n ρ = 0 := by
    simpa [hρ_ne_zero, sub_ne_zero.2 hρ_ne.symm, NeZero.ne] using hcount_res
  have h_entire : entireL ψ ρ ≠ 0 := (analyticOrderNatAt_entireL_eq_zero_iff ψ ρ).1
    (Finset.sum_eq_zero_iff.1 h_count ψ (Finset.mem_univ ψ))
  -- Away from `s = 1`, `entireL ψ` is `L(s, ψ)` or `(s - 1) L(s, ψ)`.
  rw [entireL] at h_entire
  split_ifs at h_entire with hψ
  · subst hψ
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ_ne] at h_entire
    exact right_ne_zero_of_mul h_entire
  · exact h_entire

end New

open Complex DirichletCharacter Filter Real New
namespace NexusZ

theorem rightOfHalfMean (A : ArithmeticBound) : DirichletLNonvanishingRightOfHalf := by
  intro q _ χ ρ hρ hp
  obtain rfl | hne := eq_or_ne ρ 1
  · exact χ.LFunction_ne_zero_of_one_le_re hp le_rfl
  obtain ⟨a, ha, haρ⟩ : ∃ a : ℝ, 1 / 2 < a ∧ a < ρ.re := exists_between hρ
  have hq : 0 < q := NeZero.pos q
  let d₀ := 9240 * q - 1
  have hd : d₀ + 1 = 9240 * q := by unfold d₀; omega
  have hcop : d₀.Coprime (18480 * q) := by
    have h2 : d₀.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
    rw [show 18480 * q = 2 * (d₀ + 1) by omega]
    exact h2.mul_right (by simp)
  have bound (d : Nat.Primes) (h : (d : ℕ) ≡ d₀ [MOD 18480 * q]) :
      ∀ᶠ x : ℝ in atTop, New.primeRemainder d (18480 * q) x ≤ x ^ (a - 1) := by
    rw [show d₀ = 18480 * q / 2 - 1 by omega] at h
    rw [show a - 1 = -1 / 2 + (a - 1 / 2) by ring]
    exact A (dvd_mul_right 18480 q) h (sub_pos.2 ha)
  have hχ : (χ.changeLevel (dvd_mul_left q 18480)).LFunction ρ ≠ 0 :=
    New.nexus_nonvanishing_mean (by omega) (by omega) hcop ha bound _ hne haρ
  rw [LFunction_changeLevel _ χ hp] at hχ
  exact left_ne_zero_of_mul hχ

theorem onLineMean (A : ArithmeticBound) : DirichletLZerosOnLine := by
  intro N _ χ s hpos hlt hz
  have hn : s ≠ 1 := by aesop
  have hn' : 1 - s ≠ 1 := by aesop
  have hg : χ.gammaFactor s ≠ 0 := by
    grind [gammaFactor, Gammaℝ_ne_zero_of_re_pos, add_re, one_re]
  have hz' : LFunction χ⁻¹ (1 - s) = 0 :=
    (gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero χ s hpos.ne' hn hz).resolve_left hg
  have h1 : s.re ≤ 1 / 2 := le_of_not_gt fun ht ↦ rightOfHalfMean A N χ s ht (.inr hn) hz
  have h2 : (1 - s).re ≤ 1 / 2 :=
    le_of_not_gt fun ht ↦ rightOfHalfMean A N χ⁻¹ (1 - s) ht (.inr hn') hz'
  rw [sub_re, one_re] at h2
  linarith
end NexusZ
