import Mathlib.Analysis.InnerProductSpace.Basic

/-! Joint elimination in a triangular quadratic form. -/

namespace Karman.Wake

/-- Solve the triangular system on the entire eliminated space `G`. The remaining
quadratic form and its error allowance give the bound on the kernel of `f`. -/
theorem joint_elim {F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (X : G ≃ₗ[ℂ] G) (Z : F →ₗ[ℂ] G) (S : F →L[ℂ] F) (f : F →L[ℂ] ℂ)
    (J : F → G → ℝ) (B e : ℝ)
    (hj : ∀ x y, J x y ≤ ‖X y + Z x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2)
    (hs : ∀ x, f x = 0 → 0 ≤ (inner ℂ x (((B-e : ℝ) • ContinuousLinearMap.id ℂ F - S) x)).re) :
    ∃ Y : F →ₗ[ℂ] G, ∀ x, f x = 0 → J x (Y x) ≤ B * ‖x‖^2 := by
  let Y := -(X.symm.toLinearMap.comp Z)
  refine ⟨Y, fun x hx => (hj x (Y x)).trans ?_⟩
  have hcancel : X (Y x) + Z x = 0 := by
    change X (-X.symm (Z x)) + Z x = 0
    rw [map_neg, X.apply_symm_apply, neg_add_cancel]
  rw [hcancel, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  have h := hs x hx
  change 0 ≤ (inner ℂ x ((B - e) • x - S x)).re at h
  have hn : (inner ℂ x x).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [inner_sub_right, Complex.sub_re, inner_smul_right_eq_smul, Complex.smul_re,
    smul_eq_mul, hn, sub_mul, sub_nonneg] at h
  exact le_sub_iff_add_le.mp h

#print axioms joint_elim

end Karman.Wake
