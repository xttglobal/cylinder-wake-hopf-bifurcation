import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- A perturbation smaller than the trial vector retains a nonzero trial
component, even after subtracting an orthogonal correction. -/
theorem trial_projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u U X : E) (hu : ‖U - u‖ < ‖u‖) (hx : inner ℂ u X = 0) :
    inner ℂ u (U - X) ≠ 0 := by
  rw [inner_sub_right, hx, sub_zero]
  intro h
  have hpos := lt_of_le_of_lt (norm_nonneg _) hu
  have hlt := (norm_inner_le_norm (𝕜 := ℂ) u (U - u)).trans_lt
    (mul_lt_mul_of_pos_left hu hpos)
  rw [inner_sub_right, h, zero_sub, norm_neg, ← inner_self_re_eq_norm,
    inner_self_eq_norm_mul_norm] at hlt
  exact lt_irrefl _ hlt

/-- Normalization converts the relative residual bound into an absolute one
while preserving the trial vector's orthogonal complement. -/
theorem trial_gap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : E) (L : E →L[ℂ] E) (r : ℝ) (h : ‖L u‖ ≤ r * ‖u‖) (hu : 0.98 < ‖u‖) :
    let v := (‖u‖ : ℂ)⁻¹ • u
    ‖v‖ = 1 ∧ ‖L v‖ ≤ r ∧ (∀ x, inner ℂ v x = 0 ↔ inner ℂ u x = 0) := by
  have hpos : 0 < ‖u‖ := lt_trans (by norm_num) hu
  have hne := norm_pos_iff.mp hpos
  refine ⟨norm_smul_inv_norm hne, ?_, ?_⟩
  · have hc : ‖(‖u‖ : ℂ)⁻¹‖ = ‖u‖⁻¹ := by simp
    rw [map_smul, norm_smul, hc, ← div_eq_inv_mul]
    exact (div_le_iff₀ hpos).mpr h
  · intro x
    simp [inner_smul_left, hne]

#print axioms trial_projection
#print axioms trial_gap

end Karman.Wake
