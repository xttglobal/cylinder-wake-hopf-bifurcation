import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- Combine Young's inequality for the square with the weighted Fourier
estimate. The fourth power of the norm constant is at most 1/(4πK²). -/
theorem fourth_mass {K V L F : ℝ} (hk : 0 < K) (hv : 0 ≤ V) (hf : 0 ≤ F)
    (hY : L^2 ≤ 1 / (2*Real.pi) * F^2)
    (hH : F^4 ≤ V^4 * (Real.pi / K^2)) :
    L ≤ Real.sqrt (Real.sqrt (1 / (12.56 * K^2))) * V := by
  clear hf
  refine le_of_sq_le_sq (hY.trans ?_) (mul_nonneg (Real.sqrt_nonneg _) hv)
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt (Real.sqrt_nonneg _)]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg V))
  rw [mul_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity),
    ← pow_mul F, ← pow_mul V]
  calc
    _ ≤ (1 / (2*Real.pi))^2 * (V^4 * (Real.pi / K^2)) :=
      mul_le_mul_of_nonneg_left hH (sq_nonneg _)
    _ = 1 / (4*Real.pi * K^2) * V^4 := by
      field_simp
      <;> ring
    _ ≤ _ := by
      have hp : 12.56 ≤ 4*Real.pi := by linarith only [Real.pi_gt_d2]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right hp (sq_nonneg K))) (by positivity)

#print axioms fourth_mass

end Karman.Wake
