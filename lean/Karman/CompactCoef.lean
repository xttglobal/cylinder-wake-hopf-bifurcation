import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Componentwise error bounds imply the squared coefficient bound in `compact_float`. -/
theorem compact_coef (a b : ℂ) (x y : ℝ)
    (hx : |a.re - b.re| ≤ 1.0000000000001 * x)
    (hy : |a.im - b.im| ≤ 1.0000000000001 * y) :
    ‖a - b‖ ^ 2 ≤ 1.000000000001 * (x ^ 2 + y ^ 2) := by
  have h := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx 2)
    (pow_le_pow_left₀ (abs_nonneg _) hy 2)
  rw [sq_abs, sq_abs, mul_pow, mul_pow, ← mul_add] at h
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← sq, ← sq]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (add_nonneg (sq_nonneg x) (sq_nonneg y)))

#print axioms compact_coef

end Karman.Wake
