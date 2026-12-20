import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Scaling the whole-line Schur estimate for the wake kernel -/

open MeasureTheory

namespace Karman.Wake

/-- Substituting `s = t * x` in the whole-line integral leaves a factor of
`|t| ^ (-1 / 4)` after accounting for the Jacobian. -/
theorem schur_scale (t : ℝ) (ht : t ≠ 0)
    (h : (∫ s : ℝ, 1 / (Real.sqrt |1 - s| * |s| ^ (0.75 : ℝ))) ≤ 20) :
    (∫ s : ℝ, 1 / (Real.sqrt |t - s| * |s| ^ (0.75 : ℝ))) ≤ 20 / |t| ^ (0.25 : ℝ) := by
  let k (a x : ℝ) := 1 / (Real.sqrt |a - x| * |x| ^ (0.75 : ℝ))
  have hp := abs_pos.mpr ht
  have hpow : Real.sqrt |t| * |t| ^ (0.75 : ℝ) = |t| ^ (0.25 : ℝ) * |t| := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp, show (1 / 2 : ℝ) + 0.75 = 0.25 + 1 by norm_num,
      Real.rpow_add hp, Real.rpow_one]
  have hscale (x : ℝ) : k t (t * x) = k 1 x / |t| ^ (0.25 : ℝ) / |t| := by
    rw [div_div]
    unfold k
    rw [show t - t * x = t * (1 - x) by rw [mul_sub, mul_one], abs_mul, abs_mul,
      Real.sqrt_mul hp.le, Real.mul_rpow hp.le (abs_nonneg x), mul_mul_mul_comm,
      hpow, div_mul_eq_div_div_swap]
  have hs := Measure.integral_comp_mul_left (k t) t
  simp_rw [hscale] at hs
  rw [integral_div, integral_div, abs_inv, smul_eq_mul, ← div_eq_inv_mul, div_left_inj' hp.ne'] at hs
  calc
    (∫ s : ℝ, k t s) = (∫ x : ℝ, k 1 x) / |t| ^ (0.25 : ℝ) := hs.symm
    _ ≤ _ := div_le_div_of_nonneg_right h (Real.rpow_nonneg hp.le _)

#print axioms schur_scale

end Karman.Wake
