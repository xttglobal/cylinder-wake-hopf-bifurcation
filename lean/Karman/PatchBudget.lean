import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Combine the scaled trial error with the stress, flow and join residuals
divided by the spectral gap. -/
theorem patch_budget {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] E) (u W r s j : E) (κ : ℂ) (x y z m d : ℝ)
    (hu : L u = r + s + j) (hr : ‖r‖ ≤ x) (hs : ‖s‖ ≤ y) (hj : ‖j‖ ≤ z)
    (hk : ‖κ‖ ≤ m) (hd : ‖κ • u - W‖ ≤ d) :
    ‖κ • u - W‖ + ‖L (κ • u)‖ / 0.088 ≤ d + m * (x + y + z) / 0.088 := by
  refine add_le_add hd (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [map_smul, hu, norm_smul]
  refine mul_le_mul hk ?_ (norm_nonneg _) ((norm_nonneg _).trans hk)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hr hs)) hj)

#print axioms patch_budget

end Karman.Wake
