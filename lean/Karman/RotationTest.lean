import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The diagonal comparison acts on both members of an adjoint pair. -/
namespace Karman.Wake
open scoped InnerProduct ComplexConjugate
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (L : E →L[ℂ] E) (Λ : E →L[ℂ] F) {d : ℂ} {c b : ℝ}

theorem rotation_dual
    (h : ∀ x, c * ‖x‖^2 ≤ (d * inner ℂ x (L x)).re + ‖Λ x‖^2) :
    ∀ x, c * ‖x‖^2 ≤ (conj d * inner ℂ x ((L†) x)).re + ‖Λ x‖^2 := by
  intro x
  rw [L.adjoint_inner_right, ← inner_conj_symm, ← map_mul, Complex.conj_re]
  exact h x

theorem rotation_norm (hd : ‖d‖ ≤ b)
    (h : ∀ x, c * ‖x‖^2 ≤ (d * inner ℂ x (L x)).re + ‖Λ x‖^2) :
    ∀ x, c * ‖x‖^2 ≤ b * ‖(L†) x‖ * ‖x‖ + ‖Λ x‖^2 := by
  intro x
  refine (h x).trans (add_le_add_left ?_ _)
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, ← L.adjoint_inner_left, mul_assoc b]
  exact mul_le_mul hd (norm_inner_le_norm _ _) (norm_nonneg _) ((norm_nonneg d).trans hd)

#print axioms rotation_dual
#print axioms rotation_norm
end Karman.Wake
