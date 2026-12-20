import Karman.PencilTail

/-! # Remainder bounds for the direct and adjoint trial modes -/

namespace Karman.Wake
open JetData

/-- Add the three residual bounds and the reciprocal remainder. -/
theorem jet_rest {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : ℂ) (S : ℝ) (hh : ‖h‖ ≤ S * H0) (hS : S ≤ 0.6251)
    (K : E →L[ℂ] E) (hk : ∀ x, ‖K x‖ ≤ ‖x‖) (x R a b c : E)
    (p q r : ℝ)
    (he : R = a + b + c +
      ((LC : ℂ) / ((LC : ℂ) + h) - (1 - h / (LC : ℂ) + (h / (LC : ℂ)) ^ 2)) • K x)
    (ha : ‖a‖ ≤ p) (hb : ‖b‖ ≤ q) (hc : ‖c‖ ≤ r) :
    ‖R‖ ≤ p + q + r + tail S * ‖x‖ := by
  have hab := (norm_add_le a b).trans (add_le_add ha hb)
  have habc := (norm_add_le (a + b) c).trans (add_le_add hab hc)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add habc
    (pencil_tail_unit h S hh (hS.trans (by norm_num)) K hk x))

/-- In the adjoint estimate the factor 1 / 0.186 scales the first three terms. -/
theorem jet_rest_adj {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : ℂ) (S : ℝ) (hh : ‖h‖ ≤ S * H0) (hS : S ≤ 0.6251)
    (K : E →L[ℂ] E) (hk : ∀ x, ‖K x‖ ≤ ‖x‖) (x R a b c : E)
    (p q r : ℝ)
    (he : R = a + b + c +
      ((LC : ℂ) / ((LC : ℂ) + h) - (1 - h / (LC : ℂ) + (h / (LC : ℂ)) ^ 2)) • K x)
    (ha : ‖a‖ ≤ p / 0.186) (hb : ‖b‖ ≤ q / 0.186) (hc : ‖c‖ ≤ r / 0.186) :
    ‖R‖ ≤ (p + q + r) / 0.186 + tail S * ‖x‖ := by
  rw [add_div, add_div]
  exact jet_rest h S hh hS K hk x R a b c _ _ _ he ha hb hc

#print axioms jet_rest
#print axioms jet_rest_adj

end Karman.Wake
