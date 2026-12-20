import Karman.GridBase
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- Bound the sampled norm and the reported radius from their squared discrepancy. -/
theorem grid_node {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (h : |r ^ 2 - a ^ 2| ≤ 0.000000001 * a ^ 2) :
    a ≤ 1.000000001 * r ∧ r ≤ 1.0000000005 * a := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  constructor
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) hr)
    rw [mul_pow]
    linarith only [hlo, sq_nonneg a]
  · apply grid_base_square ha
    linarith only [hhi]

#print axioms grid_node
end Karman.Wake
