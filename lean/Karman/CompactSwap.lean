import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic

namespace Karman.Wake

/-- Sum the compact mode weights by global index using vanishing outside each cell's support. -/
theorem compact_swap {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : ι → Finset κ) (p q x y : ι → κ → ℝ)
    (hz : ∀ c i, i ∉ s c → p c i = 0 ∧ q c i = 0 ∧ x c i = 0 ∧ y c i = 0) :
    (∑ c, ∑ i ∈ s c, 64 * (2 * (p c i + q c i) + 0.035 * (x c i + y c i))) =
    ∑ i, ∑ c, 64 * (2 * (p c i + q c i) + 0.035 * (x c i + y c i)) := by
  calc
    _ = ∑ c, ∑ i, 64 * (2 * (p c i + q c i) + 0.035 * (x c i + y c i)) := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      obtain ⟨hp, hq, hx, hy⟩ := hz c i hi
      simp only [hp, hq, hx, hy, add_zero, mul_zero]
    _ = _ := Finset.sum_comm

#print axioms compact_swap

end Karman.Wake
