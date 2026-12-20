import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake

/-- Bound a quadratic expansion with a norm-bounded remainder on `|s| ≤ d`. -/
theorem double_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x x₀ x₁ x₂ : E) (s d a b c r : ℝ)
    (hs : |s| ≤ d) (ha : ‖x₀‖ ≤ a) (hb : ‖x₁‖ ≤ b) (hc : ‖x₂‖ ≤ c)
    (hr : ‖x - (x₀ + s • x₁ + (s^2) • x₂)‖ ≤ r) :
    ‖x‖ ≤ a + d*b + d^2*c + r := by
  have h₁ : ‖s • x₁‖ ≤ d*b := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hs hb (norm_nonneg _) ((abs_nonneg _).trans hs)
  have h₂ : ‖(s^2) • x₂‖ ≤ d^2*c := by
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 2) hc (norm_nonneg _) (sq_nonneg _)
  exact (norm_le_norm_add_norm_sub' x _).trans
    (add_le_add (norm_add_le_of_le (norm_add_le_of_le ha h₁) h₂) hr)

#print axioms double_step

end Karman.Wake
