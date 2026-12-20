import Karman.SecondResponse
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Enclose the scaled second harmonic about its rounded complex center. The
fixed-mode error already includes the product of the two trial residuals. -/
theorem response_center {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (b L h h₀ d₀ q db dL : E) (R S : ℝ)
    (adj : ∀ x, inner ℂ q x = inner ℂ L x - inner ℂ d₀ (T x))
    (exactSol : T h = b + db) (inv : ∀ x, ‖x‖ ≤ (1.0011 / 0.0733) * ‖T x‖)
    (hr : ‖db‖ ≤ R) (hs : ‖dL‖ ≤ S)
    (c : ℂ) (h₀c : ‖inner ℂ L h₀ + inner ℂ d₀ (b - T h₀) - c‖ +
      (1.0011 / 0.0733) * (‖b - T h₀‖ * ‖q‖) ≤ 3.922 / 10^9)
    (hr₀ : ‖b - T h₀‖ ≤ 0.00003613) (hq : ‖q‖ ≤ 0.000006472)
    (hc : 1000000 * c = ⟨-0.05024, -0.167052⟩)
    (a : ℝ) (ha : ‖inner ℂ d₀ db‖ + ‖inner ℂ dL h₀‖ ≤ a)
    (hsum : 3.922 / 10^9 + a +
      (1.0011 / 0.0733) * (R * (S + 0.000006472) + S * 0.00003613) ≤
        0.1161 / 1000000) :
    ‖1000000 * inner ℂ (L + dL) h - ⟨-0.05024, -0.167052⟩‖ ≤ 0.1161 := by
  have hm : (0 : ℝ) ≤ 1.0011 / 0.0733 := by norm_num
  have hchange := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl S) hq) ((norm_nonneg _).trans hr))
    (mul_le_mul_of_nonneg_left hr₀ ((norm_nonneg _).trans hs))) hm
  have herr : ‖inner ℂ (L + dL) h - c‖ ≤ 0.1161 / 1000000 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (inner ℂ L h₀ + inner ℂ d₀ (b - T h₀)) _).trans ?_
    refine (add_le_add (second_response T b L h h₀ d₀ q db dL R S _
      adj exactSol inv hm hr hs) le_rfl).trans ?_
    refine le_trans ?_ ((add_le_add (add_le_add h₀c ha) hchange).trans hsum)
    rw [add_assoc (‖b - T h₀‖ * ‖q‖), mul_add (1.0011 / 0.0733)]
    exact le_of_eq (by ac_rfl)
  rw [← hc, ← mul_sub, norm_mul, Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 1000000)).trans
    (by norm_num)

#print axioms response_center

end Karman.Wake

