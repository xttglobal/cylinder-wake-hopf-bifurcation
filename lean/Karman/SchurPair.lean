import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Karman.Wake

/-- Once the complementary equation cancels the pairing with `Y`, the correction
costs the product of the two residual bounds divided by the gap. -/
theorem schur_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →L[ℂ] E) (U Z X Y Z' : E) (j A t : ℂ) (g r s p : ℝ)
    (hg : 0 < g) (hx : g * ‖X‖ ≤ ‖L U‖) (hu : ‖L U‖ ≤ r) (hz : ‖Z'‖ ≤ s)
    (hadj : ∀ x, inner ℂ Z (L x) = inner ℂ Z' x)
    (hy : inner ℂ Y (L (U - X)) = 0)
    (hj : j = inner ℂ (Z - Y) (L (U - X)))
    (hp : ‖inner ℂ Z (L U) - A*t‖ ≤ p) :
    ‖j - A*t‖ ≤ p + r*s/g := by
  have he : j - A*t = (inner ℂ Z (L U) - A*t) - inner ℂ Z' X := by
    rw [hj, inner_sub_left, hy, sub_zero, map_sub, inner_sub_right, hadj X, sub_right_comm]
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add hp ?_)
  have hX : ‖X‖ ≤ r/g := (le_div_iff₀' hg).mpr (hx.trans hu)
  calc
    _ ≤ ‖Z'‖ * ‖X‖ := norm_inner_le_norm _ _
    _ ≤ s * (r/g) := mul_le_mul hz hX (norm_nonneg _) ((norm_nonneg _).trans hz)
    _ = _ := by rw [← mul_div_assoc, mul_comm s r]

/-- The direct gap closes the range and the adjoint gap kills its orthogonal
complement. The two complementary spaces may be different. -/
theorem schur_surjective {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {g : ℝ} (hg : 0 < g)
    (hd : ∀ x, g * ‖x‖ ≤ ‖L x‖)
    (ha : ∀ x, g * ‖x‖ ≤ ‖ContinuousLinearMap.adjoint L x‖) :
    Function.Surjective L := by
  obtain ⟨_, hL⟩ := (antilipschitzWith_iff_exists_mul_le_norm (f := L)).mpr ⟨g, hg, hd⟩
  obtain ⟨_, hA⟩ := (antilipschitzWith_iff_exists_mul_le_norm
    (f := ContinuousLinearMap.adjoint L)).mpr ⟨g, hg, ha⟩
  have hclosed : IsClosed (L.range : Set F) := hL.isClosed_range L.uniformContinuous
  haveI := hclosed.completeSpace_coe
  have htop : L.range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, L.orthogonal_range, LinearMap.ker_eq_bot]
    exact hA.injective
  exact LinearMap.range_eq_top.mp htop

#print axioms schur_pair
#print axioms schur_surjective

end Karman.Wake
