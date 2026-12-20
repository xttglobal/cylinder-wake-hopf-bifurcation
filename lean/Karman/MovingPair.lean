import Karman.Localization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-! # Variation of the corrected trial pair in the moving base flow -/

namespace Karman.Wake

noncomputable section

def insidePrice (a b : ℝ) := 0.034 + 1.27 * a / 0.186 + 12.7 * b + 92 * a * b

def outsidePrice (a b : ℝ) := 1.1e-12 + 9e-6 * a / 0.186 + 3.2e-6 * b + a * b / 0.186

/-- Expand in the two corrections and collect the inside and outside bounds separately. -/
theorem moving_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℂ) (U Z X Y : E) (a b C N : ℝ)
    (hu : ‖B U Z‖ ≤ 0.034 * C + 1.1e-12 * N)
    (hx : ‖B X Z‖ ≤ 1.27 * a / 0.186 * C + 9e-6 * a / 0.186 * N)
    (hy : ‖B U Y‖ ≤ 12.7 * b * C + 3.2e-6 * b * N)
    (hxy : ‖B X Y‖ ≤ 92 * a * b * C + a * b / 0.186 * N) :
    ‖B (U - X) (Z - Y)‖ ≤ insidePrice a b * C + outsidePrice a b * N := by
  rw [map_sub (B (U - X)), map_sub B, sub_apply, sub_apply]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add hu hx))
    ((norm_sub_le _ _).trans (add_le_add hy hxy))).trans_eq ?_
  simp only [insidePrice, outsidePrice, add_mul]
  ac_rfl

/-- Apply the real-parameter correction bounds at the coarse zero. -/
theorem moving_coarse {dj : ℂ}
    (h : ‖dj‖ ≤ LC * (insidePrice (0.000121 / 0.060) (0.000189 / 0.060) * 0.000334 +
      outsidePrice (0.000121 / 0.060) (0.000189 / 0.060) * 0.00920)) :
    ‖dj‖ ≤ LC * 0.000042 := by
  refine h.trans ?_
  simp only [LC, insidePrice, outsidePrice, ← Rat.cast_ofScientific (K := ℝ),
    ← Rat.cast_ofNat (α := ℝ) 92, ← Rat.cast_mul (α := ℝ), ← Rat.cast_div (α := ℝ),
    ← Rat.cast_add (α := ℝ), Rat.cast_le]
  decide +kernel

#print axioms moving_pair
#print axioms moving_coarse

end

end Karman.Wake
