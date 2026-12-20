import Karman.DoubleData
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake

/-- Combine the frequency shift and the two error terms in the dual residual. -/
theorem double_dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : DoubleData) (x t m g v : E) (w : ℝ) (hw : |w - 8.55605483| ≤ doubleDW)
    (eqn : x - t = (2 * (w - 8.55605483)) • m + g + v)
    (hm : ‖m‖ ≤ D.md / 0.373) (hg : ‖g‖ ≤ DoubleData.G₁ * D.inn 1 / 0.373)
    (hv : ‖v‖ ≤ DoubleData.G₂ * D.a 1 / 0.373) : ‖x - t‖ ≤ D.pd := by
  have hc : ‖2 * (w - 8.55605483)‖ ≤ 2 * doubleDW := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  have hshift : ‖(2 * (w - 8.55605483)) • m‖ ≤ 2 * doubleDW * D.md / 0.373 := by
    rw [norm_smul, mul_div_assoc]
    exact mul_le_mul hc hm (norm_nonneg _) ((norm_nonneg _).trans hc)
  rw [eqn, DoubleData.pd, add_div, add_div]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hshift hg)) hv)

#print axioms double_dual

end Karman.Wake
