import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cutoff derivative and its complement in the scaled incident-field profiles. -/

namespace Karman.Wake

theorem inc_cut_deriv (t y : ℝ) (ht : 0 < t) (hy : y ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / (1 + (y * s / 6) ^ 2))
      (-(y / 2) * (4 * (y * (t / 6)) / (1 + (y * (t / 6)) ^ 2) ^ 2) / 6) t ∧
    2 / y * (1 - 1 / (1 + (y * t / 6) ^ 2)) =
      (t / 6) * (2 * (y * (t / 6)) / (1 + (y * (t / 6)) ^ 2)) := by
  have hd : 1 + (y * t / 6) ^ 2 ≠ 0 := by positivity
  constructor
  · have h := (hasDerivAt_const_mul (x := t) y).div_const 6
    refine ((hasDerivAt_const t (1 : ℝ)).div ((h.pow 2).const_add 1) hd).congr_deriv ?_
    norm_num
    ring
  · rw [← mul_div_assoc y t 6]
    field_simp
    ring

#print axioms inc_cut_deriv

end Karman.Wake
