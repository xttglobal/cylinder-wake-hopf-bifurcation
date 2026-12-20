import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Angular integral of the cubed algebraic wake profile. -/

open Filter MeasureTheory

namespace Karman.Wake

private noncomputable def angleKernel (x : ℝ) : ℝ :=
  1 / ((1 + x^2) * Real.sqrt (1 + x^2))

private theorem angleKernel_continuous : Continuous angleKernel := by
  unfold angleKernel
  exact continuous_const.div (by fun_prop) (fun x => by positivity)

private theorem angleKernel_deriv (x : ℝ) :
    HasDerivAt (fun t => t / Real.sqrt (1 + t^2)) (angleKernel x) x := by
  have hp : 0 < 1 + x^2 := by positivity
  have hs : 0 < Real.sqrt (1 + x^2) := Real.sqrt_pos.mpr hp
  have hd := (((hasDerivAt_id' x).fun_pow 2).const_add 1).sqrt hp.ne'
  convert! (hasDerivAt_id' x).fun_div hd hs.ne' using 1
  norm_num [angleKernel]
  rw [Real.sq_sqrt hp.le]
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

/-- The primitive takes values in [-1, 1], uniformly in the endpoints. -/
private theorem angleKernel_bound (a b : ℝ) :
    (∫ x in a..b, angleKernel x) ≤ 2 := by
  have h (x : ℝ) : |x / Real.sqrt (1 + x^2)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (by positivity)]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => angleKernel_deriv x)
    (angleKernel_continuous.intervalIntegrable a b)]
  linarith [(abs_le.mp (h a)).1, (abs_le.mp (h b)).2]

/-- Rescale the angular bound and exhaust the real line by symmetric intervals. -/
theorem alg_angle {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (f y : ℝ → ℝ)
    (hf : ∀ θ, f θ = 0 ∨ (f θ ≤ 1 / ((1+2*(y θ)^2)*Real.sqrt (1+2*(y θ)^2)) / r^2 ∧
      l*r*θ^2/Real.pi^2 ≤ (y θ)^2)) :
    (∫ θ : ℝ, f θ) ≤ 2*Real.pi/Real.sqrt (2*l*r)/r^2 := by
  by_cases hi : Integrable f
  · let c := Real.sqrt (2*l*r) / Real.pi
    have hc : 0 < c := by unfold c; positivity
    have hm (θ : ℝ) : f θ ≤ angleKernel (θ*c) / r^2 := by
      rcases hf θ with h | ⟨h, hy⟩
      · rw [h]; unfold angleKernel; positivity
      have ht : 1 + (θ*c)^2 ≤ 1 + 2*(y θ)^2 := by
        unfold c
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
        calc
          _ = 1 + 2 * (l*r*θ^2 / Real.pi^2) := by ring
          _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hy (by norm_num)) _
      apply h.trans
      apply div_le_div_of_nonneg_right _ (sq_nonneg r)
      unfold angleKernel
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul ht (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _) (by positivity))
    have hcont : Continuous (fun θ => angleKernel (θ*c) / r^2) :=
      (angleKernel_continuous.comp (continuous_id'.mul continuous_const)).div_const _
    refine le_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot
      tendsto_id) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change (∫ θ in -t..t, f θ) ≤ _
    calc
      _ ≤ ∫ θ in -t..t, angleKernel (θ*c) / r^2 :=
        intervalIntegral.integral_mono (by linarith) hi.intervalIntegrable
          (hcont.intervalIntegrable _ _) hm
      _ ≤ c⁻¹ * 2 / r^2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_right
          angleKernel hc.ne', smul_eq_mul]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (angleKernel_bound _ _) (by positivity)) (sq_nonneg r)
      _ = _ := by unfold c; rw [inv_div]; ring
  · rw [integral_undef hi]
    positivity

#print axioms alg_angle

end Karman.Wake
