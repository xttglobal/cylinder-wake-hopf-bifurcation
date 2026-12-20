import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Positivity

/-! Transfer auxiliary stress bounds to the Gram residual and the high modes. -/

namespace Karman.Wake
open scoped InnerProduct

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private theorem flux_test (J : E →L[ℂ] G) (hJ : ∀ v, ‖J v‖ ≤ ‖v‖)
    {y : F} {g : G} {w : E} (h : inner ℂ y y = inner ℂ g (J w)) :
    ‖y‖^2 ≤ ‖g‖ * ‖w‖ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_re_eq_norm, h]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hJ w) (norm_nonneg g))

/-- Testing against the adjoint residual bounds it by the stress norm,
leaving both penalty terms unchanged. -/
theorem gram_flux [CompleteSpace E] [CompleteSpace F]
    (Λ : E →L[ℂ] F) (A : E →L[ℂ] E) (J : E →L[ℂ] G) (hJ : ∀ v, ‖J v‖ ≤ ‖v‖)
    (x : F) (v : E) (g : G) (m a : ℝ)
    (h : ∀ w, inner ℂ x (Λ w) - inner ℂ (A v) w = inner ℂ g (J w))
    (hg : ‖g‖^2 + (0.2 * ‖v‖)^2 + (0.15 * m)^2 ≤ a) :
    ‖(Λ†) x - A v‖^2 + (0.2 * ‖v‖)^2 + (0.15 * m)^2 ≤ a := by
  let r := (Λ†) x - A v
  have hr : ‖r‖ ≤ ‖g‖ := by
    by_cases hz : r = 0
    · rw [hz, norm_zero]
      exact norm_nonneg _
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    rw [← sq]
    apply flux_test J hJ
    dsimp only [r]
    rw [inner_sub_left, Λ.adjoint_inner_left]
    exact h r
  exact (add_le_add_left (add_le_add_left (pow_le_pow_left₀ (norm_nonneg r) hr 2) _) _).trans hg

/-- Testing with the image of the input converts the dual stress bound
into a squared norm estimate for the observation operator. -/
theorem gram_high (Λ : E →L[ℂ] F) (J : E →L[ℂ] G) (hJ : ∀ v, ‖J v‖ ≤ ‖v‖)
    (h : ∀ x, ∃ g, (∀ w, inner ℂ x (Λ w) = inner ℂ g (J w)) ∧
      ‖g‖^2 ≤ 0.356898 * ‖x‖^2) : ∀ w, ‖Λ w‖^2 ≤ 0.356898 * ‖w‖^2 := by
  intro w
  by_cases hw : Λ w = 0
  · rw [hw, norm_zero, zero_pow (by decide)]
    positivity
  obtain ⟨g, he, hg⟩ := h (Λ w)
  have ht := flux_test J hJ (he w)
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hw) 2)
  calc
    ‖Λ w‖^2 * ‖Λ w‖^2 = (‖Λ w‖^2)^2 := (sq _).symm
    _ ≤ (‖g‖ * ‖w‖)^2 := pow_le_pow_left₀ (sq_nonneg _) ht 2
    _ = ‖g‖^2 * ‖w‖^2 := mul_pow _ _ _
    _ ≤ 0.356898 * ‖Λ w‖^2 * ‖w‖^2 := mul_le_mul_of_nonneg_right hg (sq_nonneg _)
    _ = 0.356898 * ‖w‖^2 * ‖Λ w‖^2 := mul_right_comm _ _ _

#print axioms gram_flux
#print axioms gram_high

end Karman.Wake
