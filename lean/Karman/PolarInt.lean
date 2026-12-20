import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-! The planar integral of the squared potential kernel in polar coordinates. -/

open MeasureTheory Set
open scoped Real

namespace Karman.Wake

theorem polar_int (K : ℝ) (hK : 0 < K)
    (hr : (∫ r in Ioi (0 : ℝ), r * (1 / (r ^ 2 + K ^ 2) ^ 2)) = 1 / (2 * K ^ 2)) :
    (∫ z : ℂ, 1 / (‖z‖ ^ 2 + K ^ 2) ^ 2) = π / K ^ 2 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = (∫ r in Ioi (0 : ℝ), r * (1 / (r ^ 2 + K ^ 2) ^ 2)) *
        ∫ _θ in Ioo (-π) π, (1 : ℝ) := by
      rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
      simp only [Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul, mul_one]
    _ = π / K ^ 2 := by
      rw [hr, setIntegral_const, Real.volume_real_Ioo_of_le (neg_le_self Real.pi_pos.le),
        smul_eq_mul, mul_one, sub_neg_eq_add, ← two_mul]
      field_simp

#print axioms polar_int

end Karman.Wake
