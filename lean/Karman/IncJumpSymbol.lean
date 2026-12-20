import Karman.PotentialIntegrals

open MeasureTheory Real

namespace Karman.Wake

/-- Squared multiplier at the jump, integrated in the longitudinal frequency
with Fourier normalization. -/
theorem inc_jump_symbol (y : ℝ) (hy : y ≠ 0) :
    (∫ x : ℝ, (2 * y / (x ^ 2 + y ^ 2)) ^ 2) / (2 * π) = 1 / |y| := by
  have h (x : ℝ) : (2 * y / (x ^ 2 + y ^ 2)) ^ 2 =
      (2 ^ 2 * |y| ^ 2) * ((|y| ^ 2 + x ^ 2) ^ 2)⁻¹ := by
    rw [div_pow, mul_pow, sq_abs, add_comm (x ^ 2), div_eq_mul_inv]
  simp_rw [h]
  rw [integral_const_mul, potential_four (abs_pos.mpr hy)]
  field_simp [Real.pi_ne_zero] <;> ring

#print axioms inc_jump_symbol

end Karman.Wake
