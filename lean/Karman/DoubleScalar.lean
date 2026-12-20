import Karman.DoubleStep
import Karman.PairNorm

namespace Karman.Wake

/-- Bound the error in a quadratic pairing using enclosures of its four coefficients. -/
theorem double_scalar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : ℂ) (L h z u v w : E) (J₀ J₂ J₃ J₄ : ℂ) (r₀ r₂ r₃ r₄ t d r : ℝ)
    (ht : |t| ≤ d) (h₀ : ‖inner ℂ L h - J₀‖ ≤ r₀) (h₂ : ‖inner ℂ z u - J₂‖ ≤ r₂)
    (h₃ : ‖inner ℂ z v - J₃‖ ≤ r₃) (h₄ : ‖inner ℂ z w - J₄‖ ≤ r₄)
    (hr : ‖x - (inner ℂ L h + inner ℂ z (u + t • v + (t^2) • w))‖ ≤ r) :
    ‖x - (J₀ + J₂)‖ ≤ r₀ + r₂ + d*(pairNorm J₃ + r₃) + d^2*(pairNorm J₄ + r₄) + r := by
  refine double_step _ (inner ℂ L h + inner ℂ z u - (J₀ + J₂)) (inner ℂ z v) (inner ℂ z w)
    t d _ _ _ r ht ?_ ?_ ?_ ?_
  · rw [add_sub_add_comm]
    exact norm_add_le_of_le h₀ h₂
  · exact (norm_le_norm_add_norm_sub' _ J₃).trans (add_le_add (pair_norm J₃) h₃)
  · exact (norm_le_norm_add_norm_sub' _ J₄).trans (add_le_add (pair_norm J₄) h₄)
  · rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_sub_sub_cancel_right]
    simpa only [inner_add_right, inner_smul_right_eq_smul, add_assoc] using hr

#print axioms double_scalar

end Karman.Wake
