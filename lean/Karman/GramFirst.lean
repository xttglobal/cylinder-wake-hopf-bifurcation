import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! Adjoint lower bound on the preimage of the first Gram test hyperplane. -/

namespace Karman.Wake
open scoped InnerProduct

-- Complete the three squares in the residual, trial norm and mass. The
-- last two shifts round up 0.16 * (0.090 + 0.00271) / 0.2 and 0.16 * 0.0431 / 0.15.
private theorem first_gram_arith {x y s r t m : ℝ}
    (hx : 0 < x) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hc : 0.2989 * x^2 ≤ 1.00006 * y * x + s^2)
    (hg : r^2 + (0.2 * t)^2 + (0.15 * m)^2 ≤ 0.160591 * s^2)
    (hp : s^2 ≤ r * x + (0.00271 * t + 0.0431 * m) * x + t * y) :
    0.090 * x < y := by
  by_contra! h
  linarith only [hc, hg, hp, mul_le_mul_of_nonneg_right h hx.le,
    mul_le_mul_of_nonneg_left h ht, mul_nonneg ht hx.le, mul_nonneg hm hx.le,
    sq_nonneg (r - 0.16 * x), sq_nonneg (0.2 * t - 0.0742 * x),
    sq_nonneg (0.15 * m - 0.046 * x), sq_pos_of_pos hx]

/-- Pull the exceptional functional back by Λ. On its kernel the augmented
Gram estimate bounds the pairing of the residual with the test vector. -/
theorem gram_first {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (L A : E →L[ℂ] E) (Λ : E →L[ℂ] F) (f : F →L[ℂ] ℂ)
    (mass : E → ℝ) (hm : ∀ v, 0 ≤ mass v)
    (hc : ∀ w, 0.2989 * ‖w‖^2 ≤ 1.00006 * ‖(L†) w‖ * ‖w‖ + ‖Λ w‖^2)
    (hd : ∀ v, ‖(L - A) v‖ ≤ 0.00271 * ‖v‖ + 0.0431 * mass v)
    (hg : ∀ x, f x = 0 → ∃ v, ‖(Λ†) x - A v‖^2 + (0.2 * ‖v‖)^2 +
        (0.15 * mass v)^2 ≤ 0.160591 * ‖x‖^2) :
    ∃ g : E →L[ℂ] ℂ, ∀ w, g w = 0 → w ≠ 0 → 0.090 * ‖w‖ < ‖(L†) w‖ := by
  refine ⟨f.comp Λ, ?_⟩
  intro w hw hw0
  obtain ⟨v, hv⟩ := hg (Λ w) hw
  refine first_gram_arith (norm_pos_iff.mpr hw0) (norm_nonneg _) (hm v) (hc w) hv ?_
  have he : inner ℂ (Λ w) (Λ w) =
      inner ℂ ((Λ†) (Λ w) - A v) w - inner ℂ ((L - A) v) w + inner ℂ v ((L†) w) := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_left,
      Λ.adjoint_inner_left, L.adjoint_inner_right, sub_sub_sub_cancel_right, sub_add_cancel]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_re_eq_norm, he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hd v) (norm_nonneg w)))))
    (norm_inner_le_norm _ _))

#print axioms gram_first

end Karman.Wake
