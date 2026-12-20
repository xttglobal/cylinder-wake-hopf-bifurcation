import Karman.CompactOverlap
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Bound the Laplacian and gradient contributions on one compact cell by
the weighted squared norms of the individual basis contributions. -/
theorem compact_cell {E ι : Type} [NormedAddCommGroup E] (s : Finset ι)
    (hs : s.card ≤ 64) (p q x y : ι → E) (κ : ℝ) (hk : κ ≤ 0.035) :
    ‖(∑ i ∈ s, p i) + (∑ i ∈ s, q i)‖ ^ 2 +
      κ * (‖∑ i ∈ s, x i‖ ^ 2 + ‖∑ i ∈ s, y i‖ ^ 2) ≤
      ∑ i ∈ s, 64 * (2 * (‖p i‖^2 + ‖q i‖^2) + 0.035 * (‖x i‖^2 + ‖y i‖^2)) := by
  have htwo (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans add_sq_le
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mul_add (64 : ℝ), mul_left_comm (64 : ℝ) 2, mul_left_comm (64 : ℝ) 0.035]
  simp only [mul_add (64 : ℝ)]
  refine add_le_add ((htwo _ _).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left
      (add_le_add (compact_overlap s hs p) (compact_overlap s hs q)) zero_le_two
  · refine (mul_le_mul_of_nonneg_right hk (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add (compact_overlap s hs x) (compact_overlap s hs y)) (by norm_num)

#print axioms compact_cell

end Karman.Wake
