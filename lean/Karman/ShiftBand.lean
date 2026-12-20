import Karman.Localization
import Karman.Statement
import Mathlib.Analysis.InnerProductSpace.Defs

namespace Karman.Wake

/-- Add the rounding error of the harmonic centre to the frequency window. -/
theorem shift_band {k : ℕ} {nu ω : ℝ} (hn : |nu - 8.5561| ≤ 0.00251)
    (hw : |(k : ℝ) * 8.5561 - ω| ≤ 0.000001 * k) :
    |(k : ℝ) * nu - ω| ≤ 0.002511 * k := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have ht := abs_sub_le ((k : ℝ) * nu) (k * 8.5561) ω
  rw [← mul_sub, abs_mul, abs_of_nonneg hk, mul_comm (k : ℝ) |nu - 8.5561|] at ht
  refine (ht.trans (add_le_add (mul_le_mul_of_nonneg_right hn hk) hw)).trans_eq ?_
  rw [← add_mul]
  norm_num

/-- Undo the normalization of the second harmonic uniformly on the outer interval. -/
theorem scale_second {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) {l : ℝ} (hl : l ∈ J)
    (h : ∀ x, 0.0733 * ‖x‖ ≤ ‖((↑(LC / l) : ℂ) • T) x‖) :
    ∀ x, ‖x‖ ≤ (1.0011 / 0.0733) * ‖T x‖ := by
  have hc : 0 < LC ∧ LC < 1.0011 * 23.4608 := by
    simp only [LC, ← Rat.cast_ofScientific (K := ℝ), ← Rat.cast_mul (α := ℝ),
      Rat.cast_pos, Rat.cast_lt]
    decide +kernel
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  have hs : LC / l ≤ 1.0011 :=
    (div_le_iff₀ hp).mpr (hc.2.le.trans (mul_le_mul_of_nonneg_left hl.1 (by norm_num)))
  intro x
  have hx := h x
  rw [ContinuousLinearMap.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (div_pos hc.1 hp).le] at hx
  rw [div_mul_eq_mul_div₀, le_div_iff₀ (by norm_num : (0 : ℝ) < 0.0733), mul_comm ‖x‖]
  exact hx.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

#print axioms shift_band
#print axioms scale_second

end Karman.Wake
