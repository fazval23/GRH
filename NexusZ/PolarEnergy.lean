/-
NEXUS-Z I. Modified from the twist selection and residue calculations of
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/New/Reduction/Zeros/Criterion.lean. Apache-2.0, see LICENSE.
Changes: use the joint L¹ and polar energy certificate on a selected twist.
-/
import NexusZ.TwistL1

open Complex Filter Nat Real Set MeasureTheory Topology

namespace New

/-- For a character of the enlarged level, the vanishing polar energy forces zero multiplicity. -/
theorem nexus_nonvanishing {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ}
    (hd₀_mod : d₀ % 8 = 7) (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (h_bound : ∀ d : Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
      ∀ᶠ x : ℝ in atTop, primeRemainder d q₀ x ≤ x ^ (β - 1))
    (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    ψ.LFunction ρ ≠ 0 := by
  obtain ⟨d, r, _, _, hr, _, henergy⟩ :=
    nexus_prime_remainder hq₀ hd₀_mod hd₀_cop hβ h_bound ρ
  let n (s : ℂ) : ℕ := ∑ χ : DirichletCharacter ℂ q₀, analyticOrderNatAt (entireL χ) s
  have hres : r ρ = 0 := by
    by_contra hne
    exact (ne_of_gt (pow_pos (norm_pos_iff.mpr hne) 2)) (henergy ρ hρ_re)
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
