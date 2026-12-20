import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Karman.Wake

/-- Pointwise bounds for the corrected exterior velocity, retaining the radial
decay of the transverse component. -/
theorem inc_point (r e b x y x' y' : ℝ) (hr : 1599 ≤ r)
    (he : e ≤ 1) (hb : b ≤ 1)
    (hx : |x| ≤ 1.94*e/Real.sqrt r+(0.230+3.42*b)/r)
    (hy : |y| ≤ 0.246/r)
    (hx' : |x'| ≤ 0.00122*b/Real.sqrt r) (hy' : |y'| ≤ 0.00090/r) :
    |x+x'| ≤ 0.052 ∧ |y+y'| ≤ 0.00016 ∧ |y+y'| ≤ 0.2469/r := by
  have hs : 39.5 ≤ Real.sqrt r :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) hr)
  have hyy := (abs_add_le y y').trans (add_le_add hy hy')
  rw [← add_div, show (0.246 : ℝ) + 0.00090 = 0.2469 by norm_num] at hyy
  refine ⟨(abs_add_le x x').trans ((add_le_add hx hx').trans ?_), hyy.trans ?_, hyy⟩
  · calc
      1.94*e/Real.sqrt r + (0.230+3.42*b)/r + 0.00122*b/Real.sqrt r ≤
        1.94*1/39.5 + (0.230+3.42*1)/1599 + 0.00122*1/39.5 := by gcongr
      _ ≤ 0.052 := by norm_num
  · calc
      0.2469/r ≤ 0.2469/1599 := by gcongr
      _ ≤ 0.00016 := by norm_num

#print axioms inc_point

end Karman.Wake
