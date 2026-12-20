import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Scaling the positive half-line Schur estimate for the wake kernel -/

open MeasureTheory

namespace Karman.Wake

/-- For positive `t`, the substitution `s = t * x` preserves the positive half-line
and gives a factor of `t ^ (-1 / 4)` after accounting for the Jacobian. -/
theorem schur_half_scale (t : ℝ) (ht : 0 < t)
    (h : (∫ s in Set.Ioi (0 : ℝ), 1 / (Real.sqrt |1 - s| * |s| ^ (0.75 : ℝ))) ≤ 11) :
    (∫ s in Set.Ioi (0 : ℝ), 1 / (Real.sqrt |t - s| * |s| ^ (0.75 : ℝ))) ≤
      11 / t ^ (0.25 : ℝ) := by
  let k (a x : ℝ) := 1 / (Real.sqrt |a - x| * |x| ^ (0.75 : ℝ))
  have hpow : Real.sqrt t * t ^ (0.75 : ℝ) = t ^ (0.25 : ℝ) * t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht, show (1 / 2 : ℝ) + 0.75 = 0.25 + 1 by norm_num,
      Real.rpow_add ht, Real.rpow_one]
  have hscale (x : ℝ) : k t (t * x) = k 1 x / t ^ (0.25 : ℝ) / t := by
    rw [div_div]
    unfold k
    rw [show t - t * x = t * (1 - x) by rw [mul_sub, mul_one], abs_mul, abs_mul,
      abs_of_pos ht, Real.sqrt_mul ht.le, Real.mul_rpow ht.le (abs_nonneg x),
      mul_mul_mul_comm, hpow, div_mul_eq_div_div_swap]
  have hs := integral_comp_mul_left_Ioi (k t) 0 ht
  simp_rw [hscale] at hs
  rw [integral_div, integral_div, mul_zero, smul_eq_mul, ← div_eq_inv_mul,
    div_left_inj' ht.ne'] at hs
  calc
    (∫ s in Set.Ioi (0 : ℝ), k t s) =
        (∫ x in Set.Ioi (0 : ℝ), k 1 x) / t ^ (0.25 : ℝ) := hs.symm
    _ ≤ _ := div_le_div_of_nonneg_right h (Real.rpow_nonneg ht.le _)

#print axioms schur_half_scale

end Karman.Wake
