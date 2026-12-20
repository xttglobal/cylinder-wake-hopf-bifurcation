import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

namespace Karman.Wake

/-- Bound the compact mode's cell sum by the product of the two axis sums,
using a majorant for the radial weight. -/
theorem compact_axis {ι κ : Type} [Fintype ι] [Fintype κ]
    (r x t : ι → ℝ) (u : κ → ℝ) (d : ℝ) (p : ι × κ → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hu : ∀ j, 0 ≤ u j)
    (hr : ∀ i, r i ≤ x i)
    (hp : ∀ i j, p (i,j) ≤ d^2 * (r i * t i) * u j) :
    (∑ a, p a) ≤ d^2 * ((∑ i, x i * t i) * (∑ j, u j)) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (hp i j).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hr i) (ht i)) (sq_nonneg d))
    (hu j)

#print axioms compact_axis

end Karman.Wake
