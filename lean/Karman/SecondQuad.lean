import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt

namespace Karman.Wake

/-- Separate the two linear trial pairings from the quadratic errors.
The forcing error is paired against the fixed adjoint field `d`. -/
theorem second_quad {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (B L : E →ₗ[ℝ] E →ₗ[ℝ] F) (P Z x y : E) (d h : F)
    {W C a b H X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ W) (hc : 0 ≤ C)
    (hd : ‖d‖ ≤ 0.001249)
    (h₁ : ‖inner ℂ d (B P x + B x P)‖ ≤ X)
    (h₂ : ‖inner ℂ (L x Z + L P y) h‖ ≤ Y)
    (h₃ : ‖B x x‖ ≤ W / Real.sqrt 2 * (C*a)^2)
    (h₄ : ‖inner ℂ (L x y) h‖ ≤ Real.sqrt 2 * H * C * a * b) :
    ‖inner ℂ d (B (P+x) (P+x) - B P P)‖ +
    ‖inner ℂ (L (P+x) (Z+y) - L P Z) h‖ ≤
    X + Y + (W / 2 * Real.sqrt 2 * (C*a)^2 * 0.001249 + Real.sqrt 2 * H * C * a * b) := by
  clear ha hb hw hc
  have expand (A : E →ₗ[ℝ] E →ₗ[ℝ] F) (U v : E) :
      A (P+x) (U+v) - A P U = A P v + A x U + A x v := by
    rw [map_add A, LinearMap.add_apply, map_add, map_add, add_assoc,
      add_sub_cancel_left, ← add_assoc]
  rw [expand B, expand L, add_comm (L P y) (L x Z), inner_add_right, inner_add_left,
    add_add_add_comm]
  refine add_le_add ((norm_add_le _ _).trans (add_le_add h₁ ?_))
    ((norm_add_le _ _).trans (add_le_add h₂ h₄))
  refine (norm_inner_le_norm _ _).trans ?_
  rw [div_eq_mul_inv W, ← Real.sqrt_div_self, ← mul_div_assoc, ← div_mul_eq_mul_div] at h₃
  rw [mul_comm ‖d‖]
  exact mul_le_mul h₃ hd (norm_nonneg _) ((norm_nonneg _).trans h₃)

#print axioms second_quad

end Karman.Wake
