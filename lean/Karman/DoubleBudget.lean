import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Combine the error in the center with the product of the two residual bounds. -/
theorem double_budget {x c A : ℂ} {N r rh rd h d : ℝ}
    (ha : ‖A-x‖ ≤ r) (hn : ‖x-c‖ ≤ N) (hH : 0 ≤ h) (hD : 0 ≤ d)
    (hh : h ≤ rh) (hd : d ≤ rd)
    (hp : N + r + 1.0011/0.0733*rh*rd < 3.922/10^9) :
    ‖A-c‖ + 1.0011/0.0733*(h*d) ≤ 3.922/10^9 := by
  refine le_trans (add_le_add ?_ ?_) hp.le
  · rw [add_comm N r]
    exact (norm_sub_le_norm_sub_add_norm_sub A x c).trans (add_le_add ha hn)
  · rw [mul_assoc _ rh rd]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hh hd hD (hH.trans hh)) (by norm_num)

#print axioms double_budget

end Karman.Wake
