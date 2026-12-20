import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- The final inflation covers the rounding of the numerator, the squared
minimum weight and the quotient in the relative Gram error bound. -/
theorem gram_last (e m M a b c d q : ℝ) (he : 0 ≤ e) (hm : 0 < m) (hM : m ≤ M)
    (ha : 2 * M + e ≤ 1.00000000000001 * a) (hb : e * a ≤ 1.00000000000001 * b)
    (hc : 0 < c ∧ c ≤ 1.00000000000001 * m ^ 2) (hd : b / c ≤ 1.00000000000001 * d)
    (hq : 1.00000000000099 * d ≤ 1.00000000000001 * q) :
    e * (2 * M + e) / m ^ 2 ≤ q := by
  have ha₀ : 0 ≤ a := by linarith only [hm, hM, he, ha]
  have hb₀ : 0 ≤ b := by linarith only [mul_nonneg he ha₀, hb]
  have hd₀ : 0 ≤ d := by linarith only [div_nonneg hb₀ hc.1.le, hd]
  apply (div_le_iff₀ (pow_pos hm 2)).mpr
  linarith only [mul_le_mul_of_nonneg_left ha he, hb, hb₀, (div_le_iff₀ hc.1).mp hd,
    mul_le_mul_of_nonneg_left hc.2 hd₀, mul_le_mul_of_nonneg_right hq (sq_nonneg m)]

#print axioms gram_last

end Karman.Wake
