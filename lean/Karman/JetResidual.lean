import Karman.JetStress

/-! # Direct and adjoint residual bounds from the stress and trial jets -/

namespace Karman.Wake

open JetData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem add_stress_bound {x y : E} {A B : ℝ} (hx : ‖x‖ ≤ A) (hr : ‖y - x‖ ≤ B) :
    ‖y‖ ≤ A + B :=
  (norm_le_norm_sub_add y x).trans ((add_le_add hr hx).trans_eq (add_comm _ _))

theorem residual_direct {s t : ℂ} {S D G : ℝ} (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ D)
    (a b : ℕ → E) (y : E)
    (ha : ∀ i ∈ Finset.range 13, ‖a i‖ ≤ up * (rr 0 i + dr 0 i))
    (hb : ∀ i ∈ Finset.range 6, ‖b i‖ ≤ up * (vv 0 i + dv 0 i))
    (htail : 0 ≤ tail S)
    (hr : ‖y - ∑ i ∈ Finset.range 13, monoC s t i • a i‖ ≤
      LC * G * weight 0 + outer * weight 6 + nonlinear S * weight 4 +
        tail S * ‖∑ i ∈ Finset.range 6, monoC s t i • b i‖) :
    ‖y‖ ≤ direct S D G := by
  have ht' := mul_le_mul_of_nonneg_left (trial_bound hs ht 0 b hb) htail
  have h := add_stress_bound (stress_bound hs ht 0 a ha) (hr.trans (add_le_add le_rfl ht'))
  simpa only [direct, add_assoc] using h

theorem residual_adjoint {s t : ℂ} {S D G : ℝ} (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ D)
    (a b : ℕ → E) (y : E)
    (ha : ∀ i ∈ Finset.range 13, ‖a i‖ ≤ up * (rr 1 i + dr 1 i))
    (hb : ∀ i ∈ Finset.range 6, ‖b i‖ ≤ up * (vv 1 i + dv 1 i))
    (htail : 0 ≤ tail S)
    (hr : ‖y - ∑ i ∈ Finset.range 13, monoC s t i • a i‖ ≤
      (LC * G * weight 1 + outer * weight 7 +
        nonlinear S * ‖∑ i ∈ Finset.range 6, monoC s t i • b i‖) / 0.186 +
        tail S * ‖∑ i ∈ Finset.range 6, monoC s t i • b i‖) :
    ‖y‖ ≤ adjoint S D G := by
  have hz := trial_bound hs ht 1 b hb
  have hn : 0 ≤ nonlinear S := by
    unfold nonlinear
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have h := add_stress_bound (stress_bound hs ht 1 a ha) (hr.trans (add_le_add
    (div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hn))
      (by norm_num))
    (mul_le_mul_of_nonneg_left hz htail)))
  simpa only [adjoint, add_assoc] using h

#print axioms residual_direct
#print axioms residual_adjoint

end Karman.Wake

