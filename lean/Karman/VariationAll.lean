import Karman.SpeedParts

/-! # Variation bounds for the selected vectors and their perturbations -/

namespace Karman.Wake

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Both contributions to a mixed pairing carry the same perturbation weight. -/
private theorem variation_parts (W : E →L[ℂ] E) (x y : E) (a b A B w : ℝ)
    (ha : a * 1.00000001 < A) (hb : b * 1.00000001 < B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : 0 ≤ w)
    (h : ∃ u v : ℂ, inner ℂ y (W x) = (LC : ℂ) * (u + v) ∧
      ‖u‖ ≤ a * w * 0.000334 ∧ ‖v‖ ≤ b * w * 0.00920) :
    ‖inner ℂ y (W x)‖ ≤ LC * (A * w * 0.000334 + B * w * 0.00920) := by
  have bound {c C k : ℝ} (hc : c * 1.00000001 < C) (hC : 0 ≤ C)
      (hk : 0 ≤ k) : c * w * k ≤ C * w * k := by
    have hp : (1 : ℝ) ≤ 1.00000001 := by norm_num
    have hle : c ≤ C := le_of_mul_le_mul_right
      (hc.le.trans (le_mul_of_one_le_right hC hp)) (zero_lt_one.trans_le hp)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hw) hk
  exact speed_pieces W x y _ _ _ _ (bound ha hA (by norm_num))
    (bound hb hB (by norm_num)) h

/-- Combine the inner and outer estimates in each of the four variation pairings. -/
theorem variation_all (W : E →L[ℂ] E) (U Z : E) (a b c d e f : ℝ)
    (ha : a * 1.00000001 < 12.7) (hb : b * 1.00000001 < 1.27)
    (hc : c * 1.00000001 < 0.034) (hd : d * 1.00000001 < 3.2e-6)
    (he : e * 1.00000001 < 9e-6) (hf : f * 1.00000001 < 1.1e-12)
    (h₀ : ∃ u v : ℂ, inner ℂ Z (W U) = (LC : ℂ) * (u + v) ∧
      ‖u‖ ≤ c * 0.000334 ∧ ‖v‖ ≤ f * 0.00920)
    (h₁ : ∀ x, ∃ u v : ℂ, inner ℂ Z (W x) = (LC : ℂ) * (u + v) ∧
      ‖u‖ ≤ b * ‖x‖ / 0.186 * 0.000334 ∧ ‖v‖ ≤ e * ‖x‖ / 0.186 * 0.00920)
    (h₂ : ∀ y, ∃ u v : ℂ, inner ℂ y (W U) = (LC : ℂ) * (u + v) ∧
      ‖u‖ ≤ a * ‖y‖ * 0.000334 ∧ ‖v‖ ≤ d * ‖y‖ * 0.00920)
    (h₃ : ∀ x y, ∃ u v : ℂ, inner ℂ y (W x) = (LC : ℂ) * (u + v) ∧
      ‖u‖ ≤ 92 * ‖x‖ * ‖y‖ * 0.000334 ∧ ‖v‖ ≤ ‖x‖ * ‖y‖ / 0.186 * 0.00920) :
    ‖inner ℂ Z (W U)‖ ≤ LC * (0.034 * 0.000334 + 1.1e-12 * 0.00920) ∧
    (∀ x, ‖inner ℂ Z (W x)‖ ≤
      LC * (1.27 * ‖x‖ / 0.186 * 0.000334 + 9e-6 * ‖x‖ / 0.186 * 0.00920)) ∧
    (∀ y, ‖inner ℂ y (W U)‖ ≤ LC * (12.7 * ‖y‖ * 0.000334 + 3.2e-6 * ‖y‖ * 0.00920)) ∧
    (∀ x y, ‖inner ℂ y (W x)‖ ≤
      LC * (92 * ‖x‖ * ‖y‖ * 0.000334 + ‖x‖ * ‖y‖ / 0.186 * 0.00920)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [mul_one] using variation_parts W U Z c f _ _ 1 hc hf
      (by norm_num) (by norm_num) zero_le_one (by simpa only [mul_one] using h₀)
  · intro x
    have hw : 0 ≤ ‖x‖ / 0.186 := div_nonneg (norm_nonneg x) (by norm_num)
    simp only [mul_div_assoc] at h₁ ⊢
    exact variation_parts W x Z b e _ _ _ hb he (by norm_num) (by norm_num) hw (h₁ x)
  · intro y
    exact variation_parts W U y a d _ _ _ ha hd (by norm_num) (by norm_num)
      (norm_nonneg y) (h₂ y)
  · intro x y
    exact speed_pieces W x y _ _ _ _ le_rfl le_rfl (h₃ x y)

#print axioms variation_parts
#print axioms variation_all

end Karman.Wake
