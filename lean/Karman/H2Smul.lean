import Karman.TestLinear
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

namespace Karman.Wake
open MeasureTheory

/-- Real scalar multiplication preserves the L² closure of the test fields. -/
theorem h2_smul_real (r : ℝ) {a : Field ℝ} (ha : H₂ a) : H₂ (r • a) := by
  refine ⟨ha.1.const_smul r, ?_⟩
  intro ε hε
  have hr : 0 < ‖r‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  obtain ⟨φ, hφ, hsmall⟩ := ha.2 (ε / (‖r‖ + 1)) (div_pos hε hr)
  refine ⟨r • φ, test_smul_real r hφ, ?_⟩
  rw [← smul_sub, lpNorm_const_smul, coe_nnnorm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    lpNorm_nonneg) ((lt_div_iff₀' hr).mp hsmall)

#print axioms h2_smul_real

end Karman.Wake
