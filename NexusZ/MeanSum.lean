import Compact
import NexusZ.Primitive

/-! The same accumulated detector as a finite sum of prime-power weights.
The constant is the actual arithmetic centering from the logarithmic derivative. -/
open Set MeasureTheory
noncomputable section
namespace NexusZ

private theorem mean_atom {n : ℕ} {t : ℝ} (hn : 1 ≤ n) (ht : (n : ℝ) ≤ Real.exp t) :
    (∫ v : ℝ in Ioc 0 t, (1 / (n:ℝ) - 1 / Real.exp v)⁺ * Real.exp v) =
      Real.exp t / n - 1 - (t - Real.log n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hlog : Real.log n ≤ t := (Real.log_le_iff_le_exp hn0).mpr ht
  have hsub : Ioc (Real.log n) t ⊆ Ioc 0 t :=
    fun _ hv ↦ ⟨(Real.log_nonneg hn1).trans_lt hv.1, hv.2⟩
  have hz (v : ℝ) (hv : v ∈ Ioc 0 t \ Ioc (Real.log n) t) :
      (1 / (n:ℝ) - 1 / Real.exp v)⁺ * Real.exp v = 0 := by
    have h : v ≤ Real.log n := le_of_not_gt fun he ↦ hv.2 ⟨he,hv.1.2⟩
    have hh := (Real.le_log_iff_exp_le hn0).mp h
    rw [posPart_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le (Real.exp_pos v) hh)),
      zero_mul]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub hz]
  calc
    _ = ∫ v : ℝ in Ioc (Real.log n) t, Real.exp v / n - 1 := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v hv
      have hh := (Real.log_le_iff_le_exp hn0).mp hv.1.le
      dsimp only
      rw [posPart_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hn0 hh))]
      have he := (Real.exp_pos v).ne'
      field_simp
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hlog]
      have hd (v : ℝ) (_ : v ∈ uIcc (Real.log n) t) :
          HasDerivAt (fun x ↦ Real.exp x / n - x) (Real.exp v / n - 1) v :=
        ((Real.hasDerivAt_exp v).div_const (n : ℝ)).sub (hasDerivAt_id' v)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun v ↦ Real.exp v / n - 1)).intervalIntegrable _ _)]
      rw [Real.exp_log hn0, div_self hn0.ne']
      ring

private theorem mean_center (c k t : ℝ) (ht : 0 ≤ t) :
    (∫ v : ℝ in Ioc 0 t, (v / k + c) * Real.exp v) =
      (Real.exp t * (t - 1) + 1) / k + c * (Real.exp t - 1) := by
  let F := fun x : ℝ ↦ ((x - 1) / k + c) * Real.exp x
  have hd (v : ℝ) (_ : v ∈ uIcc 0 t) : HasDerivAt F ((v / k + c) * Real.exp v) v := by
    apply (((((hasDerivAt_id' v).sub_const 1).div_const k).add_const c).mul
      (Real.hasDerivAt_exp v)).congr_deriv
    ring
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun v ↦ (v / k + c) * Real.exp v)).intervalIntegrable _ _)]
  simp only [F, Real.exp_zero]
  ring

/-- Closed finite formula at every real log scale t ≥ 0, including prime powers. -/
theorem accumulated_sum (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] {t : ℝ} (ht : 0 ≤ t) :
    primitive (fun v ↦ New.primeRemainder d q (Real.exp v)) t =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, New.lambdaKResidueClass d q n *
        (Real.exp t / n - 1 - (t - Real.log n))) -
      ((Real.exp t * (t-1) + 1) / q.totient + (New.logDerivMean d q 1).re * (Real.exp t - 1)) := by
  let S := Finset.Icc 1 ⌊Real.exp t⌋₊
  let F (n : ℕ) (v : ℝ) := New.lambdaKResidueClass d q n *
    ((1 / (n:ℝ) - 1 / Real.exp v)⁺ * Real.exp v)
  let C (v : ℝ) := (v / q.totient + (New.logDerivMean d q 1).re) * Real.exp v
  have hf (n : ℕ) (_ : n ∈ S) : Integrable (F n) (volume.restrict (Ioc 0 t)) := by
    have hc : Continuous (F n) := by
      simp only [F, posPart_def]
      fun_prop (disch := intro x; exact (Real.exp_pos x).ne')
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc : Integrable C (volume.restrict (Ioc 0 t)) :=
    (show Continuous C by unfold C; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hu : primitive (fun v ↦ New.primeRemainder d q (Real.exp v)) t =
      ∫ v : ℝ in Ioc 0 t, (∑ n ∈ S, F n v) - C v := by
    let g := fun v : ℝ ↦ New.primeRemainder d q (Real.exp v) * Real.exp v
    change (∫ v : ℝ in Ioi 0, (Iio t).indicator g v) = _
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    dsimp only [g, F, C, S]
    rw [New.primeRemainder_eq_sum_posPart (Real.exp_pos v) (Nat.floor_mono
      (Real.exp_le_exp.mpr hv.2)), Real.log_exp, sub_mul, sub_mul, Finset.sum_mul]
    simp only [mul_assoc]
    ring
  rw [hu, integral_sub (integrable_finsetSum S hf) hc, integral_finsetSum S hf,
    show (∫ v in Ioc 0 t, C v) = _ from mean_center _ _ _ ht]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn1, hnt⟩ := Finset.mem_Icc.mp hn
  unfold F
  rw [integral_const_mul, mean_atom hn1 ((Nat.le_floor_iff (Real.exp_pos t).le).mp hnt)]

end NexusZ

#check NexusZ.accumulated_sum
run_cmd Lean.Elab.Command.liftCoreM do
  NexusAudit.check `NexusZ.accumulated_sum [`NexusZ.primitive, `New.primeRemainder_eq_sum_posPart]
