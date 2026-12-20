import Karman.PencilTail
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Common scalar remainder bound for the two trial pairings -/

namespace Karman.Wake
open JetData

/-- Pair the residual against the opposite trial mode in either ordering. -/
theorem jet_dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (h : ℂ) (S D G : ℝ) (hh : ‖h‖ ≤ S * H0) (hS : S ≤ 0.6251)
    (K : E →L[ℂ] E) (hk : ∀ x, ‖K x‖ ≤ ‖x‖) (x y R a b c : E)
    (i j : ℕ) (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    (hx : ‖x‖ ≤ trial S D i) (hy : ‖y‖ ≤ trial S D j)
    (he : R = a + b + c +
      ((LC : ℂ) / ((LC : ℂ) + h) - (1 - h / (LC : ℂ) + (h / (LC : ℂ)) ^ 2)) • K x)
    (ha : ‖inner ℂ y a‖ ≤ LC * G * weight 2) (hb : ‖inner ℂ y b‖ ≤ outer * weight 8)
    (hc : ‖inner ℂ y c‖ ≤ nonlinear S * weight 3) :
    ‖inner ℂ y R‖ ≤ flow S D G := by
  have hS1 : S ≤ 1 := hS.trans (by norm_num)
  have ht : 0 ≤ tail S := (norm_nonneg _).trans (pencil_tail h S hh hS1)
  have hxy : ‖x‖ * ‖y‖ ≤ trial S D 0 * trial S D 1 := by
    refine (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)).trans_eq ?_
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  have hab := (norm_add_le _ _).trans (add_le_add ha hb)
  have habc := (norm_add_le _ _).trans (add_le_add hab hc)
  simp only [he, inner_add_right, flow]
  refine (norm_add_le _ _).trans (add_le_add habc ((norm_inner_le_norm _ _).trans ?_))
  rw [mul_comm ‖y‖]
  refine (mul_le_mul_of_nonneg_right (pencil_tail_unit h S hh hS1 K hk x)
    (norm_nonneg y)).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hxy ht

#print axioms jet_dual

end Karman.Wake
