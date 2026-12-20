import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- The rounded absolute sum in `../karmanhopf/tools/inverse.py` bounds
the rounding error in the signed mass sum. -/
theorem mass_price {ι : Type} [Fintype ι] (t f g : ι → ℝ)
    (hf : ∀ i, |f i - 1| ≤ 0.0000000041) (hg : ∀ i, |g i - 1| ≤ 0.0000000041) :
    |(∑ i, t i) - (∑ i, t i * f i)| ≤ 0.00000001 * ∑ i, |t i| * g i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have h : |1 - f i| ≤ 0.00000001 * g i := by
    rw [abs_sub_comm]
    exact (hf i).trans (by linarith only [(abs_le.mp (hg i)).1])
  rw [show t i - t i * f i = t i * (1 - f i) by rw [mul_sub, mul_one],
    abs_mul, mul_left_comm (0.00000001 : ℝ)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

#print axioms mass_price

end Karman.Wake
