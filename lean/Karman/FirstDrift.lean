import Karman.WeakDrift
import Karman.Localization

namespace Karman.Wake

private theorem first_drift_bounds :
    0 < LC ∧ 0 < LC - 0.03901 ∧
    0.03901 / (LC - 0.03901) + LC * 92 * 0.00000048 ≤ 0.00271 ∧
    0.32 * 0.03901 + LC * 0.0000034 + 0.005668 / 0.186 ≤ 0.0431 := by
  simp only [LC, ← Rat.cast_ofScientific (K := ℝ), ← Rat.cast_ofNat (α := ℝ) 92,
    ← Rat.cast_sub (α := ℝ), ← Rat.cast_mul (α := ℝ), ← Rat.cast_div (α := ℝ),
    ← Rat.cast_add (α := ℝ), Rat.cast_pos, Rat.cast_le]
  decide +kernel

/-- First harmonic drift with the trial vector's mass kept separate. -/
theorem first_drift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (Q : E →L[ℂ] E) (G M : E → ℝ) (hg : ∀ x, G x ≤ ‖x‖)
    (hm : ∀ x, M x ≤ ‖x‖ / 0.186) (hg0 : ∀ x, 0 ≤ G x) (hm0 : ∀ x, 0 ≤ M x)
    (h : ∀ x y, ‖inner ℂ y (Q x)‖ ≤
      0.03901 / (LC - 0.03901) * G x * G y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
      (0.32 * 0.03901 + LC * 0.0000034) * M x * G y + 0.005668 * M x * M y) :
    ∀ x, ‖Q x‖ ≤ 0.00271 * ‖x‖ + 0.0431 * M x := by
  obtain ⟨hc, hd, ha, hb⟩ := first_drift_bounds
  intro x
  have hmx := hm0 x
  by_cases hx : Q x = 0
  · rw [hx, norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  have ht := h x (Q x)
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at ht
  refine ht.trans ?_
  calc
    _ ≤ 0.03901 / (LC - 0.03901) * ‖x‖ * ‖Q x‖ + LC * 92 * 0.00000048 * ‖x‖ * ‖Q x‖ +
        (0.32 * 0.03901 + LC * 0.0000034) * M x * ‖Q x‖ +
        0.005668 * M x * (‖Q x‖ / 0.186) := by
      refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) ?_
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (hg x) (by positivity))
          (hg _) (hg0 _) (by positivity)
      · exact mul_le_mul_of_nonneg_left (hg _) (by positivity)
      · exact mul_le_mul_of_nonneg_left (hm _) (by positivity)
    _ = ((0.03901 / (LC - 0.03901) + LC * 92 * 0.00000048) * ‖x‖ +
        (0.32 * 0.03901 + LC * 0.0000034 + 0.005668 / 0.186) * M x) * ‖Q x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hb hmx)) (norm_nonneg _)

#print axioms first_drift

end Karman.Wake
