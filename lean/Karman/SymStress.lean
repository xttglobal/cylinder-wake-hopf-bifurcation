import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

/-! Pointwise estimates for the two components of the symmetric stress. -/

namespace Karman.Wake

theorem sym_stress (a b c d : ℂ) :
    2 * (‖a*c-b*d‖^2 + ‖a*d+b*c‖^2) ≤
      4 * (‖a‖^2 + ‖b‖^2) * (‖c‖^2 + ‖d‖^2) := by
  calc
    _ ≤ 2 * (2 * (‖a*c‖^2 + ‖b*d‖^2) + 2 * (‖a*d‖^2 + ‖b*c‖^2)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two
      · exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
      · exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
    _ = _ := by
      simp only [Complex.norm_mul]
      ring

theorem sym_stress_real (a b c d : ℝ) :
    2 * ((a*c-b*d)^2 + (a*d+b*c)^2) =
    2 * (a^2+b^2) * (c^2+d^2) := by
  ring

#print axioms sym_stress
#print axioms sym_stress_real

end Karman.Wake
