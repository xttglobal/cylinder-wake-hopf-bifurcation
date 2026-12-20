import Karman.DoubleData
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake

/-- Bound the primal remainder from the frequency shift and the two error terms. -/
theorem double_primal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : DoubleData) (x t m g v : E) (w : ℝ) (hw : |w-8.55605483| ≤ doubleDW)
    (eqn : x - t = (2*(w-8.55605483)) • m + g + v)
    (hm : ‖m‖ ≤ D.mh/0.373) (hg : ‖g‖ ≤ DoubleData.G₁ * D.inn 0)
    (hv : ‖v‖ ≤ DoubleData.G₂ * D.mh) : ‖x - t‖ ≤ D.ph := by
  rw [eqn, DoubleData.ph]
  refine norm_add_le_of_le (norm_add_le_of_le ?_ hg) hv
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two, mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hw zero_le_two) hm (norm_nonneg _)
    (mul_nonneg zero_le_two ((abs_nonneg _).trans hw))

#print axioms double_primal

end Karman.Wake
