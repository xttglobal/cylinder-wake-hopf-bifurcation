import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Karman.Wake

/-- Testing the adjoint against a preimage of `Y` transfers the lower bound
for the projected operator to the dual correction. -/
theorem dual_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (u z Z Y : E) (hz : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      L x - inner ℂ z (L x) • z = y)
    (hg : ∀ x, inner ℂ u x = 0 → 0.088 * ‖x‖ ≤ ‖L x - inner ℂ z (L x) • z‖)
    (hy : inner ℂ z Y = 0) (hl : ∀ x, inner ℂ u x = 0 → inner ℂ (Z - Y) (L x) = 0) :
    0.088 * ‖Y‖ ≤ ‖ContinuousLinearMap.adjoint L Z‖ := by
  obtain ⟨x, hx, hxY⟩ := (h Y hy).exists
  by_cases hzero : x = 0
  · rw [← hxY, hzero, map_zero, inner_zero_right, zero_smul, sub_zero, norm_zero, mul_zero]
    exact norm_nonneg _
  have hp : inner ℂ Z (L x) = inner ℂ Y Y := by
    have ht := hl x hx
    rw [inner_sub_left, sub_eq_zero] at ht
    rw [ht, sub_eq_iff_eq_add.mp hxY, inner_add_right, inner_smul_right,
      inner_eq_zero_symm.mp hy, mul_zero, add_zero]
  have hcs := re_inner_le_norm (𝕜 := ℂ) (ContinuousLinearMap.adjoint L Z) x
  rw [L.adjoint_inner_left, hp, inner_self_eq_norm_mul_norm] at hcs
  have hb := hg x hx
  rw [hxY] at hb
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hzero)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg Y)).trans hcs

#print axioms dual_bound

end Karman.Wake
