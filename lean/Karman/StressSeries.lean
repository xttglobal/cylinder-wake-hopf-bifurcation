import Karman.JetPoly
import Mathlib.Analysis.Complex.Basic

namespace Karman.Wake
open JetData

/-- Bound the nonconstant stress terms using the coefficient norms and both radii. -/
theorem stress_series {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (v : ℕ → E) (a : ℕ → ℝ) (s t : ℂ) (S T : ℝ)
    (hv : ∀ j ∈ Finset.range N, ‖v j‖ ≤ a j)
    (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ T) :
    ‖∑ j ∈ (Finset.range N).erase 0, monoC s t j • v j‖ ≤
      ∑ j ∈ (Finset.range N).erase 0, a j * S ^ (degree j).1 * T ^ (degree j).2 := by
  apply norm_sum_le_of_le
  intro j hj
  have h := hv j (Finset.mem_of_mem_erase hj)
  rw [norm_smul, mul_comm _ ‖v j‖, mul_assoc (a j)]
  exact mul_le_mul h (norm_monoC_le hs ht j) (norm_nonneg _) ((norm_nonneg _).trans h)

#print axioms stress_series

end Karman.Wake
