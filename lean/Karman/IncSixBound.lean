import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- The symbol energy bound and the slice estimates give the first incident row's
sixth-norm constant uniformly in the parameter. -/
theorem inc_six_bound (l b d z u : ℝ) (hl : 23.44 ≤ l)
    (he : z^2 + l^2*b^2 ≤ 1) (hd : d^2 ≤ b*z)
    (hu : u^6 ≤ d^4*z^2) : u ≤ 0.26 := by
  have hl₀ : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have hd' : d^4 ≤ (b*z)^2 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg d) hd 2
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by norm_num)
  apply le_of_mul_le_mul_left _ (pow_pos hl₀ 2)
  calc
    l^2 * u^6 ≤ l^2 * ((b*z)^2 * z^2) :=
      mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right hd' (sq_nonneg z)))
        (sq_nonneg l)
    _ = l^2*b^2 * (z^2)^2 := by ring
    _ ≤ (1-z^2) * (z^2)^2 :=
      mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.mpr he) (sq_nonneg _)
    _ ≤ 4/27 := by
      linarith only [mul_nonneg (sq_nonneg (3*z^2-2)) (show 0 ≤ 3*z^2+1 by positivity)]
    _ ≤ 23.44^2 * 0.26^6 := by norm_num
    _ ≤ l^2 * 0.26^6 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 2) (by norm_num)

#print axioms inc_six_bound

end Karman.Wake
