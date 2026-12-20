import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real MeasureTheory Set

namespace Karman.Wake

/-- The two pieces of the jump majorant contribute a constant and a logarithm. -/
theorem inc_jump_int (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    (∫ y in Ioc (0 : ℝ) a, (y/a)^4/y) + (∫ y in Ioc a 1, 1/y) =
      1/4 + Real.log (1/a) := by
  rw [← intervalIntegral.integral_of_le ha'.le, integral_one_div_of_pos ha one_pos]
  refine congrArg (· + Real.log (1/a)) ?_
  calc
    (∫ y in Ioc (0 : ℝ) a, (y/a)^4/y) = ∫ y in Ioc (0 : ℝ) a, y^3/a^4 := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro y hy
      dsimp only
      rw [div_pow, div_right_comm, show y^4 = y^3 * y from pow_succ y 3,
        mul_div_cancel_right₀ _ hy.1.ne']
    _ = 1/4 := by
      rw [← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_div, integral_pow,
        zero_pow (by decide : 3 + 1 ≠ 0), sub_zero, div_right_comm, div_self (pow_ne_zero _ ha.ne')]
      norm_num

/-- Bound the squared jump profile by its quartic and constant envelopes. -/
theorem inc_jump_cut (a y : ℝ) (ha : 0 < a) (hy : 0 < y) :
    (1-1/(1+(y/a)^2))^2/y ≤ min ((y/a)^4/y) (1/y) := by
  have ht := pow_pos (div_pos hy ha) 2
  have hd := add_pos one_pos ht
  have hn := div_nonneg ht.le hd.le
  rw [one_sub_div hd.ne', add_sub_cancel_left]
  refine le_min (div_le_div_of_nonneg_right ?_ hy.le) (div_le_div_of_nonneg_right ?_ hy.le)
  · rw [show (y/a)^4 = ((y/a)^2)^2 from pow_mul _ 2 2]
    exact pow_le_pow_left₀ hn (div_le_self ht.le (le_add_of_nonneg_right ht.le)) 2
  · have h := (div_le_one hd).mpr (le_add_of_nonneg_left zero_le_one)
    simpa only [one_pow] using pow_le_pow_left₀ hn h 2

#print axioms inc_jump_int
#print axioms inc_jump_cut

end Karman.Wake
