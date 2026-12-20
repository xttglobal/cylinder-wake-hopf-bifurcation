import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- Test the two curl pairings at their representing vector to bound its norm. -/
theorem curl_terms {E F H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : E) (Y : F) (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (h : ∀ w : F, ∃ p q r s : H, inner ℂ Y w = inner ℂ p q + inner ℂ r s ∧
      ‖p‖ ≤ ‖v‖ ∧ ‖q‖ ≤ b * ‖w‖ * z ∧ ‖r‖ ≤ ‖w‖ ∧ ‖s‖ ≤ a * ‖v‖ * z) :
    ‖Y‖ ≤ (a + b) * z * ‖v‖ := by
  by_cases hY : Y = 0
  · rw [hY, norm_zero]
    exact mul_nonneg (mul_nonneg (add_nonneg ha hb) hz) (norm_nonneg v)
  obtain ⟨p, q, r, s, he, hp, hq, hr, hs⟩ := h Y
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hY)
  calc
    ‖Y‖ * ‖Y‖ = ‖inner ℂ Y Y‖ := by
      rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
    _ = ‖inner ℂ p q + inner ℂ r s‖ := by rw [he]
    _ ≤ ‖inner ℂ p q‖ + ‖inner ℂ r s‖ := norm_add_le _ _
    _ ≤ ‖p‖ * ‖q‖ + ‖r‖ * ‖s‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖v‖ * (b * ‖Y‖ * z) + ‖Y‖ * (a * ‖v‖ * z) :=
      add_le_add (mul_le_mul hp hq (norm_nonneg q) (norm_nonneg v))
        (mul_le_mul hr hs (norm_nonneg s) (norm_nonneg Y))
    _ = (a + b) * z * ‖v‖ * ‖Y‖ := by ring

/-- The two mass pairings share a test vector, so their norm costs add. -/
theorem curl_mass {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v p q : H) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ‖p‖ ≤ a) (hq : ‖q‖ ≤ b) :
    ‖inner ℂ p v + inner ℂ q v‖ ≤ (a + b) * ‖v‖ := by
  rw [← inner_add_left]
  exact (norm_inner_le_norm (𝕜 := ℂ) (p + q) v).trans
    (mul_le_mul ((norm_add_le p q).trans (add_le_add hp hq)) le_rfl
      (norm_nonneg v) (add_nonneg ha hb))

#print axioms curl_terms
#print axioms curl_mass

end Karman.Wake
