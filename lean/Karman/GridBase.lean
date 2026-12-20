import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Convert a squared grid bound to a bound on the tabulated norm. -/
theorem grid_base_square {r a : ℝ} (ha : 0 ≤ a)
    (h : r ^ 2 ≤ (1 + 0.000000001) * a ^ 2) : r ≤ 1.0000000005 * a := by
  refine le_of_sq_le_sq (h.trans ?_) (mul_nonneg (by norm_num) ha)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a)

/-- Combine the grid and quadrature factors for the base trial norm. -/
theorem grid_base_norm {r a x : ℝ} (hx : 0 ≤ x)
    (hr : r ≤ 1.0000000005 * a) (ha : a ≤ 1.00000000001 * x) :
    r ≤ 1.000000001 * x := by
  calc
    r ≤ 1.0000000005 * a := hr
    _ ≤ 1.0000000005 * (1.00000000001 * x) := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ ≤ 1.000000001 * x := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) hx

#print axioms grid_base_square
#print axioms grid_base_norm
end Karman.Wake
