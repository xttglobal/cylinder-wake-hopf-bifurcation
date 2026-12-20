import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic

namespace Karman.Wake

-- Adapted from norm_finMean_sq_le in
-- ../quintic/inputs/openai-math/lean/OAI/GroupTheory/Thompson/HilbertAverage.lean.
/-- At most 64 local contributions can overlap in a partial derivative. -/
theorem compact_overlap {E ι : Type} [NormedAddCommGroup E] (s : Finset ι)
    (hs : s.card ≤ 64) (u : ι → E) :
    ‖∑ i ∈ s, u i‖ ^ 2 ≤ 64 * ∑ i ∈ s, ‖u i‖ ^ 2 := by
  have hcard : (s.card : ℝ) ≤ 64 := by exact_mod_cast hs
  calc
    _ ≤ (∑ i ∈ s, ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s u) 2
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ‖u i‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖u i‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)

#print axioms compact_overlap

end Karman.Wake
