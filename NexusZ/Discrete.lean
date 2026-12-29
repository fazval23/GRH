import Compact

/-!
# NEXUS-Z II · The twisted DUG detector

The variable is v = log x. For a classical window H(x), take h(v) = H(exp v),
G(v) = exp(v) h'(v), L(v) = G'(v). In particular, the Jacobian exp(v)
is already included in L. The cutoff N can exceed the support.
-/

noncomputable section
open Set MeasureTheory Filter Topology
namespace NexusZ

/-- The weight contains the von Mangoldt function, including prime powers,
the class 1 modulo q, and the factor 1 − (n/d). -/
def detector (d : ℕ) [Fact d.Prime] (q N : ℕ) (h : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((q.totient : ℂ) * (New.lambdaKResidueClass d q n : ℂ) - 1) *
    h (Real.log n)

/-- Distinguish continuous from discrete centering. -/
def correction (N : ℕ) (h : ℝ → ℂ) : ℂ :=
  (∫ v : ℝ in Ioi 0, (Real.exp v : ℂ) * h v) -
    ∑ n ∈ Finset.Icc 1 N, h (Real.log n)

def kernel (q : ℕ) (L : ℝ → ℂ) (v : ℝ) : ℂ := (q.totient : ℂ) * L v

/-- Boundary data and differentiability only, without any integral identity. -/
structure LogWindow (N : ℕ) (h G L : ℝ → ℂ) : Prop where
  dh : ∀ v, HasDerivAt h ((Real.exp (-v) : ℂ) * G v) v
  dG : ∀ v, HasDerivAt G (L v) v
  cont : Continuous L
  h0 : h 0 = 0
  G0 : G 0 = 0
  tail : ∀ v, Real.log N < v → h v = 0 ∧ G v = 0 ∧ L v = 0

namespace LogWindow
variable {N : ℕ} {h G L : ℝ → ℂ}

private lemma integral_exists {f : ℝ → ℂ} (hf : Continuous f)
    (tail : ∀ v, Real.log N < v → f v = 0) : IntegrableOn f (Ioi 0) := by
  apply (hf.integrableOn_Icc (a := 0) (b := Real.log N)).of_forall_sdiff_eq_zero measurableSet_Ioi
  intro v hv
  exact tail v (lt_of_not_ge fun hle ↦ hv.2 ⟨le_of_lt hv.1, hle⟩)

private lemma vanish {f : ℝ → ℂ} (tail : ∀ v, Real.log N < v → f v = 0) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.log N)] with v hv
  exact (tail v hv).symm

variable (hw : LogWindow N h G L)
include hw

lemma integrable_L : IntegrableOn L (Ioi 0) :=
  integral_exists hw.cont (fun v hv ↦ (hw.tail v hv).2.2)

lemma integrable_vL : IntegrableOn (fun v : ℝ ↦ (v : ℂ) * L v) (Ioi 0) := by
  apply integral_exists (N := N) (Complex.continuous_ofReal.mul hw.cont)
  intro v hv
  simp [(hw.tail v hv).2.2]

lemma integrable_exp_h :
    IntegrableOn (fun v : ℝ ↦ (Real.exp v : ℂ) * h v) (Ioi 0) := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun x ↦ (hw.dh x).continuousAt
  apply integral_exists (N := N) ((Complex.continuous_ofReal.comp Real.continuous_exp).mul hc)
  intro v hv
  simp [(hw.tail v hv).1]

lemma integral_L : (∫ v : ℝ in Ioi 0, L v) = 0 := by
  have hz : Tendsto G atTop (𝓝 0) := vanish (N := N) (fun v hv ↦ (hw.tail v hv).2.1)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ ↦ hw.dG v) hw.integrable_L hz, hw.G0,
    sub_zero]

/-- The boundary terms disappear because h(0)=0 and the right tail is zero. -/
lemma integral_vL : (∫ v : ℝ in Ioi 0, (v : ℂ) * L v) =
    ∫ v : ℝ in Ioi 0, (Real.exp v : ℂ) * h v := by
  let F (v : ℝ) := (v : ℂ) * G v - (Real.exp v : ℂ) * h v
  have ht : Tendsto F atTop (𝓝 0) := by
    apply vanish (N := N)
    intro v hv
    simp [F, (hw.tail v hv).1, (hw.tail v hv).2.1]
  have hd (v : ℝ) (_ : v ∈ Ici 0) :
      HasDerivAt F ((v : ℂ) * L v - (Real.exp v : ℂ) * h v) v := by
    have e := ((hasDerivAt_id' v).ofReal_comp.mul (hw.dG v)).sub
      ((Real.hasDerivAt_exp v).ofReal_comp.mul (hw.dh v))
    apply e.congr_deriv
    rw [Real.exp_neg, Complex.ofReal_inv, Complex.ofReal_one]
    have hn : (Real.exp v : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos v).ne'
    field_simp
    ring
  apply sub_eq_zero.mp
  rw [← integral_sub hw.integrable_vL hw.integrable_exp_h,
    integral_Ioi_of_hasDerivAt_of_tendsto' hd (hw.integrable_vL.sub hw.integrable_exp_h) ht]
  simp [F, hw.h0]

/-- The positive part retains exactly n ≤ exp(v), including its endpoint. -/
def atom (n : ℕ) (v : ℝ) : ℂ :=
  (((1 / (n : ℝ) - 1 / Real.exp v)⁺ : ℝ) : ℂ)

lemma integrable_atom (n : ℕ) :
    IntegrableOn (fun v : ℝ ↦ atom n v * L v) (Ioi 0) := by
  have hc : Continuous (atom n) := by
    unfold atom
    simp only [posPart_def]
    have hn : ∀ v, Real.exp v ≠ 0 := fun v ↦ (Real.exp_pos _).ne'
    fun_prop (disch := exact hn _)
  apply integral_exists (N := N) (hc.mul hw.cont)
  intro v hv
  simp [(hw.tail v hv).2.2]

/-- For v ≥ log n the primitive is (1/n − exp(−v)) G(v) − h(v).
Its value at log n is exactly −h(log n). -/
lemma integral_atom {n : ℕ} (hn : 1 ≤ n) :
    (∫ v : ℝ in Ioi 0, atom n v * L v) = h (Real.log n) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn₁
  have hle : Ioi (Real.log n) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (Real.log_nonneg hn₁)
  have hp (v : ℝ) (hv : Real.log n ≤ v) : atom n v =
      ((1 / (n : ℝ) : ℝ) : ℂ) - (Real.exp (-v) : ℂ) := by
    have hav : (n : ℝ) ≤ Real.exp v := by
      simpa [Real.exp_log hn₀] using Real.exp_le_exp.2 hv
    unfold atom
    rw [posPart_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hn₀ hav)),
      Complex.ofReal_sub, one_div (Real.exp v), Real.exp_neg]
  have he (v : ℝ) (hv : v ∈ Ioi 0 \ Ioi (Real.log n)) : atom n v * L v = 0 := by
    have hv' : v ≤ Real.log n := le_of_not_gt hv.2
    have hav : Real.exp v ≤ n := by
      simpa [Real.exp_log hn₀] using Real.exp_le_exp.2 hv'
    unfold atom
    rw [posPart_of_nonpos (sub_nonpos.2 (one_div_le_one_div_of_le (Real.exp_pos v) hav))]
    simp
  let F (v : ℝ) := (((1 / (n : ℝ) : ℝ) : ℂ) - (Real.exp (-v) : ℂ)) * G v - h v
  have ht : Tendsto F atTop (𝓝 0) := by
    apply vanish (N := N)
    intro v hv
    simp [F, (hw.tail v hv).1, (hw.tail v hv).2.1]
  have hd (v : ℝ) (hv : v ∈ Ici (Real.log n)) : HasDerivAt F (atom n v * L v) v := by
    have e := ((((hasDerivAt_neg' v).exp.ofReal_comp).const_sub
      ((1 / (n : ℝ) : ℝ) : ℂ)).mul (hw.dG v)).sub (hw.dh v)
    apply e.congr_deriv
    rw [hp v hv]
    push_cast
    ring
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hle he,
    integral_Ioi_of_hasDerivAt_of_tendsto' hd ((hw.integrable_atom n).mono_set hle) ht]
  unfold F
  rw [Real.exp_neg, Real.exp_log hn₀, one_div]
  simp

end LogWindow

/-- Exact transfer from the arithmetic remainder of the twisted family to
the detector. The summation includes prime powers, and the correction remains. -/
theorem discrete_green (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] {N : ℕ}
    {h G L : ℝ → ℂ} (hw : LogWindow N h G L) :
    IntegrableOn (fun v : ℝ ↦ (New.primeRemainder d q (Real.exp v) : ℂ) * kernel q L v) (Ioi 0) ∧
    detector d q N h -
      (∫ v : ℝ in Ioi 0, (New.primeRemainder d q (Real.exp v) : ℂ) * kernel q L v) =
      correction N h := by
  let S := Finset.Icc 1 N
  let a (n : ℕ) := (q.totient : ℂ) * (New.lambdaKResidueClass d q n : ℂ)
  let b := (q.totient : ℂ) * ((New.logDerivMean d q 1).re : ℂ)
  let A (n : ℕ) (v : ℝ) := a n * (LogWindow.atom n v * L v)
  let R (v : ℝ) := (∑ n ∈ S, A n v) - (v : ℂ) * L v - b * L v
  have hA (n : ℕ) (_ : n ∈ S) : Integrable (A n) (volume.restrict (Ioi 0)) :=
    (hw.integrable_atom n).integrable.const_mul (a n)
  have hB := hw.integrable_L.integrable.const_mul b
  have hsum := integrable_finsetSum S hA
  have hR : IntegrableOn R (Ioi 0) := (hsum.sub hw.integrable_vL.integrable).sub hB
  have he : EqOn R (fun v : ℝ ↦ (New.primeRemainder d q (Real.exp v) : ℂ) *
      kernel q L v) (Ioi 0) := by
    intro v hv₀
    dsimp only
    by_cases hv : Real.log N < v
    · simp [R, A, kernel, (hw.tail v hv).2.2]
    have hvN : Real.exp v ≤ N := by
      have hn : N ≠ 0 := by
        intro hn
        subst N
        simp only [Nat.cast_zero, Real.log_zero, not_lt] at hv
        exact (not_lt_of_ge hv) hv₀
      simpa [Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : (0 : ℝ) < N)] using
        Real.exp_le_exp.2 (le_of_not_gt hv)
    have hφ : (q.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    rw [New.primeRemainder_eq_sum_posPart (Real.exp_pos v) (Nat.floor_le_of_le hvN),
      Real.log_exp]
    simp only [R, A, S, a, b, kernel, LogWindow.atom, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]
    rw [sub_mul, sub_mul, Finset.sum_mul]
    have hφv : (v : ℂ) / (q.totient : ℂ) * ((q.totient : ℂ) * L v) = (v : ℂ) * L v := by
      field_simp
    rw [hφv]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro n _
      ring
    · ring
  refine ⟨hR.congr_fun he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he]
  have hsumInt : (∫ v : ℝ in Ioi 0, ∑ n ∈ S, A n v) = ∑ n ∈ S, a n * h (Real.log n) := by
    rw [integral_finsetSum S hA]
    apply Finset.sum_congr rfl
    intro n hn
    unfold A
    rw [integral_const_mul, hw.integral_atom (Finset.mem_Icc.mp hn).1]
  unfold R
  have hi : Integrable (fun v : ℝ ↦ (∑ n ∈ S, A n v) - (v : ℂ) * L v)
      (volume.restrict (Ioi 0)) := hsum.sub hw.integrable_vL.integrable
  rw [integral_sub hi hB,
    integral_sub hsum hw.integrable_vL.integrable, hsumInt,
    hw.integral_vL, integral_const_mul, hw.integral_L]
  simp only [detector, correction, sub_mul, one_mul, Finset.sum_sub_distrib, S, a]
  ring


namespace LogWindow
variable {N : ℕ} {h G L : ℝ → ℂ}

private lemma cell_bound (hw : LogWindow N h G L) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ v : ℝ in Real.log n..Real.log (↑(n+1 : ℕ) : ℝ), (Real.exp v : ℂ) * h v) -
      h (Real.log n)‖ ≤
      ∫ v : ℝ in Real.log n..Real.log (↑(n+1 : ℕ) : ℝ), Real.exp (-v) * ‖G v‖ := by
  let l := Real.log n
  let r := Real.log (↑(n+1 : ℕ) : ℝ)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr : (0 : ℝ) < ↑(n+1 : ℕ) := by positivity
  have hlr : l ≤ r := Real.log_le_log hn' (by push_cast; linarith)
  let F (v : ℝ) := ((Real.exp v : ℂ) - ↑(n+1 : ℕ)) * h v
  let D (v : ℝ) := (((↑(n+1 : ℕ) : ℝ) * Real.exp (-v) - 1 : ℝ) : ℂ) * G v
  have hh : Continuous h := continuous_iff_continuousAt.2 fun x ↦ (hw.dh x).continuousAt
  have hG : Continuous G := continuous_iff_continuousAt.2 fun x ↦ (hw.dG x).continuousAt
  have hi : IntervalIntegrable (fun v : ℝ ↦ (Real.exp v : ℂ) * h v) volume l r :=
    ((Complex.continuous_ofReal.comp Real.continuous_exp).mul hh).intervalIntegrable l r
  have hj : IntervalIntegrable D volume l r := by
    apply Continuous.intervalIntegrable
    unfold D
    fun_prop
  have hd (v : ℝ) (_ : v ∈ uIcc l r) :
      HasDerivAt F ((Real.exp v : ℂ) * h v - D v) v := by
    apply (((Real.hasDerivAt_exp v).ofReal_comp.sub_const
      (↑(n+1 : ℕ) : ℂ)).mul (hw.dh v)).congr_deriv
    unfold D
    rw [Real.exp_neg]
    push_cast
    have hne : (Real.exp v : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos v).ne'
    field_simp
    ring
  have hid : (∫ v in l..r, (Real.exp v : ℂ) * h v) - h l = ∫ v in l..r, D v := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hj)
    rw [intervalIntegral.integral_sub hi hj] at e
    have e1 : F l = -h l := by
      unfold F l
      rw [Real.exp_log hn']
      push_cast
      ring
    have e2 : F r = 0 := by
      unfold F r
      rw [Real.exp_log hr]
      simp
    rw [e1, e2, sub_neg_eq_add, zero_add] at e
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact sub_eq_iff_eq_add.mp e)
  rw [hid]
  apply intervalIntegral.norm_integral_le_of_norm_le hlr
  · apply Eventually.of_forall
    intro v hv
    have hl : (n : ℝ) ≤ Real.exp v := by
      simpa only [l, Real.exp_log hn'] using Real.exp_le_exp.mpr hv.1.le
    have hu : Real.exp v ≤ (↑(n+1 : ℕ) : ℝ) := by
      simpa only [r, Real.exp_log hr] using Real.exp_le_exp.mpr hv.2
    have ha : 0 ≤ (↑(n+1 : ℕ) : ℝ) * Real.exp (-v) - 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, sub_nonneg, le_div_iff₀ (Real.exp_pos v), one_mul]
      exact hu
    have hb : (↑(n+1 : ℕ) : ℝ) * Real.exp (-v) - 1 ≤ Real.exp (-v) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ (Real.exp_pos v),
        add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
      push_cast
      linarith
    unfold D
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · apply Continuous.intervalIntegrable
    fun_prop

end LogWindow

/-- The discretization error is bounded by the total variation of h.
The weight on [log n, log(n+1)] lies between zero and exp(−v). -/
theorem correction_le {N : ℕ} {h G L : ℝ → ℂ} (hw : LogWindow N h G L) :
    ‖correction N h‖ ≤ ∫ v : ℝ in Ioi 0, Real.exp (-v) * ‖G v‖ := by
  let a (n : ℕ) := Real.log n
  let f (v : ℝ) := (Real.exp v : ℂ) * h v
  let g (v : ℝ) := Real.exp (-v) * ‖G v‖
  have hh : Continuous h := continuous_iff_continuousAt.2 fun x ↦ (hw.dh x).continuousAt
  have hG : Continuous G := continuous_iff_continuousAt.2 fun x ↦ (hw.dG x).continuousAt
  have hf : Continuous f := (Complex.continuous_ofReal.comp Real.continuous_exp).mul hh
  have hg : Continuous g := by unfold g; fun_prop
  have ht : Real.log N ≤ a (N+1) := by
    by_cases hn : N = 0
    · simp [a, hn]
    · apply Real.log_le_log (by positivity)
      push_cast
      linarith
  have hz : 0 ≤ a (N+1) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos N)
  have cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (p : ℝ → E) (hp : Continuous p) (hzp : ∀ v, Real.log N < v → p v = 0) :
      (∫ v : ℝ in Ioi 0, p v) = ∑ n ∈ Finset.Icc 1 N, ∫ v in a n..a (n+1), p v := by
    have hsub : Ioc 0 (a (N+1)) ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hs : Finset.Icc 1 N = Finset.Ico 1 (N+1) := by ext n; simp
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub,
      ← intervalIntegral.integral_of_le hz, hs,
      intervalIntegral.sum_integral_adjacent_intervals_Ico (a := a)
        (by omega : 1 ≤ N+1) (fun _ _ ↦ hp.intervalIntegrable _ _)]
    · simp [a]
    · intro v hv
      exact hzp v (ht.trans_lt (lt_of_not_ge fun hle ↦ hv.2 ⟨hv.1, hle⟩))
  have hcf := cut f hf (fun v hv ↦ by simp [f, (hw.tail v hv).1])
  have hcg := cut g hg (fun v hv ↦ by simp [g, (hw.tail v hv).2.1])
  change ‖(∫ v : ℝ in Ioi 0, f v) - ∑ n ∈ Finset.Icc 1 N, h (a n)‖ ≤ ∫ v in Ioi 0, g v
  rw [hcf, hcg, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  exact hw.cell_bound (Finset.mem_Icc.mp hn).1

end NexusZ
