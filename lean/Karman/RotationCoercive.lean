import Karman.SchurPair

namespace Karman.Wake
open scoped InnerProduct

/-- The rotated operator with the Gram correction is bijective. Its real
quadratic form gives the same lower bound for the operator and its adjoint. -/
theorem rotation_coercive {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] E) (Λ : E →L[ℂ] F) {d : ℂ} {c : ℝ}
    (hc : 0 < c) (h : ∀ x, c * ‖x‖^2 ≤ (d * inner ℂ x (L x)).re + ‖Λ x‖^2) :
    Function.Bijective (d • L + Λ† ∘L Λ : E →L[ℂ] E) := by
  let S : E →L[ℂ] E := d • L + Λ† ∘L Λ
  have hS (x : E) : c * ‖x‖^2 ≤ RCLike.re (inner ℂ x (S x)) := by
    change _ ≤ RCLike.re (inner ℂ x (d • L x + (Λ† ∘L Λ) x))
    rw [inner_add_right, inner_smul_right, map_add, ← Λ.apply_norm_sq_eq_inner_adjoint_right]
    exact h x
  have gap (A : E →L[ℂ] E) (ha : ∀ x, c * ‖x‖^2 ≤ RCLike.re (inner ℂ x (A x)))
      (x : E) : c * ‖x‖ ≤ ‖A x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
    rw [mul_assoc, ← sq, mul_comm ‖A x‖]
    exact (ha x).trans (re_inner_le_norm _ _)
  have hd := gap S hS
  obtain ⟨_, hanti⟩ := (antilipschitzWith_iff_exists_mul_le_norm (f := S)).mpr ⟨c, hc, hd⟩
  refine ⟨hanti.injective, schur_surjective S hc hd (gap (S†) ?_)⟩
  intro x
  rw [S.adjoint_inner_right, inner_re_symm]
  exact hS x

#print axioms rotation_coercive

end Karman.Wake
