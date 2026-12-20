import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

namespace Karman.Wake

/-- Projecting a residual along an isometry preserves the trial pairing in
both orders and cannot increase the residual norm. -/
theorem jet_pair_proj {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ι : E →ₗᵢ[ℂ] F)
    (x y : E) (r : F) (hr : ∀ u, inner ℂ u x = inner ℂ (ι u) r) :
    ‖x‖ ≤ ‖r‖ ∧ inner ℂ y x = inner ℂ (ι y) r ∧ inner ℂ x y = inner ℂ r (ι y) := by
  refine ⟨?_, hr y, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, norm_zero]
      exact norm_nonneg _
    have h := norm_inner_le_norm (𝕜 := ℂ) (ι x) r
    rw [← hr x, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm, ι.norm_map] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hx)
  · rw [← inner_conj_symm x y, hr y, inner_conj_symm]

#print axioms jet_pair_proj

end Karman.Wake
