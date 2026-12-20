import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- Testing the tensor pairing at its representing vector transfers the
factor of two from the squared gradient estimate to the norm bound. -/
theorem tensor_price {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (Y : E) (T : F) (G : E →ₗ[ℂ] F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : ‖T‖ ^ 2 ≤ 4 * (a * b) ^ 2)
    (hg : ∀ z, 2 * ‖G z‖ ^ 2 ≤ ‖z‖ ^ 2)
    (hy : ∀ z, inner ℂ Y z = inner ℂ T (G z)) :
    ‖Y‖ ≤ Real.sqrt 2 * a * b := by
  have hp := mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) ha) hb
  by_cases hY : Y = 0
  · rw [hY, norm_zero]
    exact hp
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hY)
  have hcs := norm_inner_le_norm (𝕜 := ℂ) T (G Y)
  rw [← hy Y, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at hcs
  refine hcs.trans (le_of_sq_le_sq ?_ (mul_nonneg hp (norm_nonneg Y)))
  calc
    (‖T‖ * ‖G Y‖) ^ 2 = ‖T‖ ^ 2 * ‖G Y‖ ^ 2 := mul_pow _ _ _
    _ ≤ 4 * (a * b) ^ 2 * ‖G Y‖ ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = 2 * (a * b) ^ 2 * (2 * ‖G Y‖ ^ 2) := by ring
    _ ≤ 2 * (a * b) ^ 2 * ‖Y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hg Y) (mul_nonneg zero_le_two (sq_nonneg _))
    _ = (Real.sqrt 2 * a * b * ‖Y‖) ^ 2 := by
      rw [mul_pow _ ‖Y‖, mul_assoc (Real.sqrt 2), mul_pow (Real.sqrt 2),
        Real.sq_sqrt zero_le_two]

#print axioms tensor_price

end Karman.Wake
