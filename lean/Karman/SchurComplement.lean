import Karman.SchurGap
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Karman.Wake

/-- The two-column gap bounds the complementary block from below on the
orthogonal complement of the trial vector. -/
theorem schur_complement {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (u z : E) (hn : ‖z‖ = 1)
    (hu : ‖L u‖ ≤ 0.0128) (hz : ‖ContinuousLinearMap.adjoint L z‖ ≤ 0.0054)
    (hg : ∀ v : E, inner ℂ u v = 0 → ‖v‖ = 1 →
      ∃ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 ∧ 0.090 ≤ ‖L (a • u + b • v)‖)
    (x : E) (hx : inner ℂ u x = 0) :
    0.088 * ‖x‖ ≤ ‖L x - inner ℂ z (L x) • z‖ := by
  by_cases h : x = 0
  · simp [h]
  let c := (‖x‖ : ℂ)⁻¹
  let v := c • x
  have hc : ‖c‖ = ‖x‖⁻¹ := by simp [c]
  have hv : ‖v‖ = 1 := norm_smul_inv_norm h
  have huv : inner ℂ u v = 0 := by simp [v, inner_smul_right, hx]
  have hzv : ‖inner ℂ z (L v)‖ ≤ 0.0054 := by
    rw [← L.adjoint_inner_left]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hv, mul_one]
    exact hz
  have hs := schur_gap L u v z hu hzv hn (hg v huv hv)
  apply (le_div_iff₀ (norm_pos_iff.mpr h)).mp
  simpa only [v, map_smul, inner_smul_right, mul_smul, ← smul_sub, norm_smul, hc,
    div_eq_inv_mul] using hs.le

/-- If the corrected residual lies on the line through the left trial vector,
the uncorrected residual controls the size of the correction. -/
theorem schur_correction_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (u z : E) (hn : ‖z‖ = 1)
    (hu : ‖L u‖ ≤ 0.0128) (hz : ‖ContinuousLinearMap.adjoint L z‖ ≤ 0.0054)
    (hg : ∀ v : E, inner ℂ u v = 0 → ‖v‖ = 1 →
      ∃ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 ∧ 0.090 ≤ ‖L (a • u + b • v)‖)
    (x : E) (hx : inner ℂ u x = 0) (U : E)
    (hc : ∃ c : ℂ, L (U - x) = c • z) : 0.088 * ‖x‖ ≤ ‖L U‖ := by
  refine (schur_complement L u z hn hu hz hg x hx).trans ?_
  obtain ⟨c, hc⟩ := hc
  have hsplit : (c + inner ℂ z (L x)) • z + (L x - inner ℂ z (L x) • z) = L U := by
    rw [add_smul, add_assoc, add_comm (inner ℂ z (L x) • z), sub_add_cancel,
      ← hc, map_sub, sub_add_cancel]
  have horth : inner ℂ ((c + inner ℂ z (L x)) • z) (L x - inner ℂ z (L x) • z) = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    simp
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsplit] at hp
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, sq, hp]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

#print axioms schur_complement
#print axioms schur_correction_bound

end Karman.Wake
