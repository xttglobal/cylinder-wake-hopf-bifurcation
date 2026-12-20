import Karman.IncRoot
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Karman.Wake

/-- Transfer the reciprocal and exponential tests to the rounded jump bound. -/
theorem inc_jump (l D : ℝ) (hl : 23.44 ≤ l)
    (hd : D = 1 / Real.sqrt (2*l)) (hr : 1 < 0.1461^2 * 2 * (23.44:ℝ))
    (hs : (1600:ℝ)/6 < ∑ i ∈ Finset.range 30, (5.59:ℝ)^i / i.factorial) :
    D ≤ 0.1461 ∧
    D * Real.sqrt (1.62^2 * (0.25+Real.log (1600/6)) / (Real.pi*40) + 0.052^2) ≤
      0.1461 * incRoot ((1.62*incRoot ((0.25+5.59)/(3.14159*40)))^2 + 0.052^2) := by
  have hD : D ≤ 0.1461 := by
    have hpos : 0 < 2*l := mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hl)
    rw [hd, div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [one_pow, mul_pow, Real.sq_sqrt hpos.le, ← mul_assoc]
    exact hr.le.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hlog : Real.log (1600/6) ≤ 5.59 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    exact hs.le.trans (Real.sum_le_exp_of_nonneg (by positivity) 30)
  have hpi : 3.14159 ≤ Real.pi :=
    le_trans (by norm_num : (3.14159:ℝ) ≤ 3.141592) Real.pi_gt_d6.le
  refine ⟨hD, mul_le_mul hD ?_ (Real.sqrt_nonneg _) (by positivity)⟩
  refine (Real.sqrt_le_sqrt ?_).trans (sqrt_incRoot _)
  refine add_le_add ?_ le_rfl
  rw [mul_div_assoc, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine le_trans ?_ (Real.sqrt_le_iff.mp (sqrt_incRoot _)).2
  exact div_le_div₀ (by positivity) (add_le_add le_rfl hlog) (by positivity)
    (mul_le_mul_of_nonneg_right hpi (by positivity))

#print axioms inc_jump

end Karman.Wake
