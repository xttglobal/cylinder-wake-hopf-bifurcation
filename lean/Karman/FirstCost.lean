import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- The allowance in the first Gram bound covers rounding both binary
penalty weights to their intended decimal values. -/
theorem first_cost {a b c x : ℝ}
    (h : a^2 + ((3602879701896397 / 18014398509481984 : ℝ) * b)^2 +
      ((5404319552844595 / 36028797018963968 : ℝ) * c)^2 ≤ 0.160590 * x^2) :
    a^2 + (0.2 * b)^2 + (0.15 * c)^2 ≤ 0.160591 * x^2 := by
  linarith only [h, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg x]

#print axioms first_cost

end Karman.Wake
