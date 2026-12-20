import Mathlib.Analysis.Complex.Norm
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.NormNum.OfScientific

namespace Karman.Wake

/-- Apply the squared angular multiplier estimate to the output cross term. -/
theorem output_cross (v : ℂ) (x f g r : ℝ) (hx : 0 ≤ x)
    (h : ‖v‖ ≤ 0.00003467*(0.00002262*r))
    (hr : r^2 ≤ (7.38+2*(harmonic 10000 : ℝ))/6.28*f^2+(f^2/6.28+1600*f*g)/10001)
    (hu : (7.38+2*(harmonic 10000 : ℝ))/6.28*f^2+(f^2/6.28+1600*f*g)/10001 ≤ (12*x)^2) :
    ‖v‖ ≤ 0.00003467*(0.00002262*(12*x)) := by
  have hrad : r ≤ 12*x :=
    (le_abs_self r).trans (abs_le_of_sq_le_sq (hr.trans hu) (mul_nonneg (by norm_num) hx))
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hrad (by norm_num)) (by norm_num))

#print axioms output_cross

end Karman.Wake
