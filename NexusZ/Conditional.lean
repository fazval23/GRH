/-
NEXUS-Z I. Adapted from the level-change and reflection arguments of
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/New/Reduction/OneSidedBound.lean and grh/src/New/Main.lean.
Apache-2.0. The sole external arithmetic inequality is now a parameter.
-/
import NexusZ.PolarEnergy
import Statements

open Complex DirichletCharacter Filter Real New
namespace NexusZ

/-- The sole deep arithmetic input at each admissible pair. -/
def ArithmeticBound : Prop :=
  ∀ {Q : ℕ} [NeZero Q], 18480 ∣ Q → ∀ {d : ℕ} [Fact d.Prime], d ≡ Q / 2 - 1 [MOD Q] →
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ x : ℝ in atTop, New.primeRemainder d Q x ≤ x ^ (-1 / 2 + ε)

theorem rightOfHalf (A : ArithmeticBound) : DirichletLNonvanishingRightOfHalf := by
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
    New.nexus_nonvanishing (by omega) (by omega) hcop ha bound _ hne haρ
  rw [LFunction_changeLevel _ χ hp] at hχ
  exact left_ne_zero_of_mul hχ

theorem onLine (A : ArithmeticBound) : DirichletLZerosOnLine := by
  intro N _ χ s hpos hlt hz
  have hn : s ≠ 1 := by aesop
  have hn' : 1 - s ≠ 1 := by aesop
  have hg : χ.gammaFactor s ≠ 0 := by
    grind [gammaFactor, Gammaℝ_ne_zero_of_re_pos, add_re, one_re]
  have hz' : LFunction χ⁻¹ (1 - s) = 0 :=
    (gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero χ s hpos.ne' hn hz).resolve_left hg
  have h1 : s.re ≤ 1 / 2 := le_of_not_gt fun ht ↦ rightOfHalf A N χ s ht (.inr hn) hz
  have h2 : (1 - s).re ≤ 1 / 2 :=
    le_of_not_gt fun ht ↦ rightOfHalf A N χ⁻¹ (1 - s) ht (.inr hn') hz'
  rw [sub_re, one_re] at h2
  linarith
end NexusZ
