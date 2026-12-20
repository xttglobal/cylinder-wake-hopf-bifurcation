import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake

/-- Combine perturbations of both vectors with the error in their computed inner product. -/
theorem double_charge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y u v : E) (J : ℂ) (a b e f : ℝ)
    (ha : ‖u‖ ≤ a) (hb : ‖v‖ ≤ b) (he : ‖x-u‖ ≤ e) (hf : ‖y-v‖ ≤ f)
    (hj : ‖inner ℂ u v - J‖ ≤ 1e-8*a*b) :
    ‖inner ℂ x y - J‖ ≤ a*f + e*(b+f) + 1e-8*a*b := by
  have hy : ‖y‖ ≤ b + f :=
    (norm_le_norm_add_norm_sub' y v).trans (add_le_add hb hf)
  have hxerr : ‖inner ℂ (x-u) y‖ ≤ e * (b+f) :=
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul he hy (norm_nonneg _) ((norm_nonneg _).trans he))
  have hyerr : ‖inner ℂ u (y-v)‖ ≤ a * f :=
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul ha hf (norm_nonneg _) ((norm_nonneg _).trans ha))
  have h := norm_add_le_of_le (norm_add_le_of_le hxerr hyerr) hj
  rw [inner_sub_left, inner_sub_right, sub_add_sub_cancel, sub_add_sub_cancel,
    add_comm (e * (b+f))] at h
  exact h

#print axioms double_charge

end Karman.Wake
