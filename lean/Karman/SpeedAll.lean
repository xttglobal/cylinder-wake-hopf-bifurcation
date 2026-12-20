import Karman.SpeedParts

/-! # The four speed pairings for the selected vectors and arbitrary perturbations -/

namespace Karman.Wake

/-- Restore the common scale and apply the coefficient bounds to the selected
pair, the two mixed pairings, and the pairing of arbitrary perturbations. -/
theorem speed_all {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W : E →L[ℂ] E) (U Z : E) (a b c d e f : ℝ)
    (ha : a * 1.00000001 < 12.7) (hb : b * 1.00000001 < 1.27)
    (hc : c * 1.00000001 < 0.034) (hd : d * 1.00000001 < 3.2e-6)
    (he : e * 1.00000001 < 9e-6) (hf : f * 1.00000001 < 1.1e-12)
    (h₀ : ∃ u v : ℂ, inner ℂ Z (W U) = (LC : ℂ) * (u + v) ∧
      ‖u‖ ≤ c * 0.00000684 ∧ ‖v‖ ≤ f * 0.000466)
    (h₁ : ∀ x, ∃ u v : ℂ, inner ℂ Z (W x) = (LC : ℂ) * (u + v) ∧
      ‖u‖ ≤ b * ‖x‖ / 0.186 * 0.00000684 ∧ ‖v‖ ≤ e * ‖x‖ / 0.186 * 0.000466)
    (h₂ : ∀ y, ∃ u v : ℂ, inner ℂ y (W U) = (LC : ℂ) * (u + v) ∧
      ‖u‖ ≤ a * ‖y‖ * 0.00000684 ∧ ‖v‖ ≤ d * ‖y‖ * 0.000466)
    (h₃ : ∀ x y, ∃ u v : ℂ, inner ℂ y (W x) = (LC : ℂ) * (u + v) ∧
      ‖u‖ ≤ 92 * ‖x‖ * ‖y‖ * 0.00000684 ∧ ‖v‖ ≤ ‖x‖ * ‖y‖ / 0.186 * 0.000466) :
    ‖inner ℂ Z (W U)‖ ≤ LC * (0.034 * 0.00000684 + 1.1e-12 * 0.000466) ∧
    (∀ x, ‖inner ℂ Z (W x)‖ ≤
      LC * (1.27 * ‖x‖ / 0.186 * 0.00000684 + 9e-6 * ‖x‖ / 0.186 * 0.000466)) ∧
    (∀ y, ‖inner ℂ y (W U)‖ ≤ LC * (12.7 * ‖y‖ * 0.00000684 + 3.2e-6 * ‖y‖ * 0.000466)) ∧
    (∀ x y, ‖inner ℂ y (W x)‖ ≤
      LC * (92 * ‖x‖ * ‖y‖ * 0.00000684 + ‖x‖ * ‖y‖ / 0.186 * 0.000466)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [mul_one] using speed_parts W U Z c f _ _ 1 1 hc hf
      (by norm_num) (by norm_num) zero_le_one zero_le_one (by simpa only [mul_one] using h₀)
  · intro x
    have ht : 0 ≤ ‖x‖ / 0.186 := div_nonneg (norm_nonneg x) (by norm_num)
    simp only [mul_div_assoc] at h₁ ⊢
    exact speed_parts W x Z b e _ _ _ _ hb he (by norm_num) (by norm_num) ht ht (h₁ x)
  · intro y
    exact speed_parts W U y a d _ _ _ _ ha hd (by norm_num) (by norm_num)
      (norm_nonneg y) (norm_nonneg y) (h₂ y)
  · intro x y
    exact speed_pieces W x y _ _ _ _ le_rfl le_rfl (h₃ x y)

#print axioms speed_all

end Karman.Wake
