import Karman.JetData
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Cubic remainder of the reciprocal factor in the pencil -/

namespace Karman.Wake

/-- Bound the error of the quadratic expansion on the scaled parameter disc. -/
theorem pencil_tail (h : ℂ) (S : ℝ) (hh : ‖h‖ ≤ S * H0) (hS : S ≤ 1) :
    ‖(LC : ℂ) / ((LC : ℂ) + h) - (1 - h / (LC : ℂ) + (h / (LC : ℂ)) ^ 2)‖ ≤
      JetData.tail S := by
  have scales : 0 < H0 ∧ H0 < LC := by
    simp only [H0, LC, Rat.cast_pos, Rat.cast_lt]
    decide +kernel
  have hc := scales.1.trans scales.2
  let x := h / (LC : ℂ)
  let r := S * H0 / LC
  have hx : ‖x‖ ≤ r := by
    rw [show x = h / (LC : ℂ) from rfl, norm_div, Complex.norm_of_nonneg hc.le]
    exact div_le_div_of_nonneg_right hh hc.le
  have hgap : 0 < 1 - r := sub_pos.mpr ((div_lt_one hc).mpr
    ((mul_le_of_le_one_left scales.1.le hS).trans_lt scales.2))
  have hden : 1 - r ≤ ‖1 + x‖ := by
    apply sub_le_iff_le_add.mpr
    simpa only [add_sub_cancel_right, norm_one] using
      (norm_sub_le (1 + x) x).trans (add_le_add le_rfl hx)
  have hfrac : (LC : ℂ) / ((LC : ℂ) + h) = 1 / (1 + x) := by
    dsimp only [x]
    rw [one_add_div (Complex.ofReal_ne_zero.mpr hc.ne'), one_div_div]
  have hcubic : 1 - (1 + x) * (1 - x + x ^ 2) = -(x ^ 3) := by ring
  change ‖(LC : ℂ) / ((LC : ℂ) + h) - (1 - x + x ^ 2)‖ ≤ r ^ 3 / (1 - r)
  rw [hfrac, div_sub' (norm_pos_iff.mp (hgap.trans_le hden)), hcubic, norm_div, norm_neg,
    norm_pow]
  exact div_le_div₀ (pow_nonneg ((norm_nonneg _).trans hx) _)
    (pow_le_pow_left₀ (norm_nonneg _) hx _) hgap hden

/-- Apply the reciprocal remainder to a contraction of a trial vector. -/
theorem pencil_tail_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : ℂ) (S : ℝ) (hh : ‖h‖ ≤ S * H0) (hS : S ≤ 1)
    (K : E →L[ℂ] E) (hk : ∀ x, ‖K x‖ ≤ ‖x‖) (x : E) :
    ‖((LC : ℂ) / ((LC : ℂ) + h) - (1 - h / (LC : ℂ) + (h / (LC : ℂ)) ^ 2)) • K x‖ ≤
      JetData.tail S * ‖x‖ := by
  rw [norm_smul]
  have ht := pencil_tail h S hh hS
  exact mul_le_mul ht (hk x) (norm_nonneg _) ((norm_nonneg _).trans ht)

#print axioms pencil_tail
#print axioms pencil_tail_unit

end Karman.Wake
