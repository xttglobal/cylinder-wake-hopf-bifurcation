import Karman.DoubleData
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake

/-- Bound the change in the pairing from the three terms of the residual. -/
theorem double_cross {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : DoubleData) (L h z x t m g v : E) (w : ℝ) (hw : |w-8.55605483| ≤ doubleDW)
    (eqn : x - t = (2*(w-8.55605483)) • m + g + v)
    (hm : ‖inner ℂ z m‖ ≤ D.mh*D.md) (hg : ‖inner ℂ z g‖ ≤ DoubleData.G₁ * D.inn 2)
    (hv : ‖v‖ ≤ DoubleData.G₂ * D.mh) (hz : ‖z‖ ≤ D.a 1) :
    ‖(inner ℂ L h + inner ℂ z x) - (inner ℂ L h + inner ℂ z t)‖ ≤ D.pc := by
  rw [add_sub_add_left_eq_sub, ← inner_sub_right, eqn, inner_add_right, inner_add_right,
    inner_smul_right_eq_smul, DoubleData.pc]
  refine norm_add_le_of_le (norm_add_le_of_le ?_ hg) ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc (2 * doubleDW)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw zero_le_two) hm (norm_nonneg _)
      (mul_nonneg zero_le_two ((abs_nonneg _).trans hw))
  · rw [mul_comm (DoubleData.G₂ * D.mh)]
    exact (norm_inner_le_norm (𝕜 := ℂ) z v).trans
      (mul_le_mul hz hv (norm_nonneg _) ((norm_nonneg _).trans hz))

#print axioms double_cross

end Karman.Wake
