import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Karman.Wake

/-- The harmonic sum up to the angular kernel cutoff is at most eleven. -/
theorem output_sum : (harmonic 10000 : ℝ) ≤ 11 := by
  have hlog : Real.log (10000 : ℕ) ≤ 10 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    calc
      _ ≤ (2.7 : ℝ) ^ 10 := by norm_num
      _ ≤ Real.exp 1 ^ 10 :=
        pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ 1 + Real.log (10000 : ℕ) := harmonic_le_one_add_log 10000
    _ ≤ 1 + (10 : ℝ) := add_le_add le_rfl hlog
    _ = 11 := by norm_num

#print axioms output_sum

end Karman.Wake
