import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic

namespace Karman.Wake

/-- The upper triangle counts every off-diagonal square twice in the Gram error. -/
theorem gram_sym_sum (A : Fin 18 → Fin 18 → ℝ) (h : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, A i j ^ 2) =
      ∑ i, ∑ j ∈ Finset.univ.filter (i ≤ ·), A i j ^ 2 * (if i = j then 1 else 2) := by
  calc
    _ = (∑ i, ∑ j, if i ≤ j then A i j ^ 2 else 0) +
        (∑ i, ∑ j, if j < i then A j i ^ 2 else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≤ j
      · rw [if_pos hij, if_neg (not_lt.mpr hij), add_zero]
      · rw [if_neg hij, if_pos (lt_of_not_ge hij), zero_add, h j i]
    _ = _ := by
      rw [Finset.sum_comm (f := fun i j : Fin 18 => if j < i then A j i ^ 2 else 0),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [if_pos hij.le, if_pos hij, if_pos hij.le, if_neg hij.ne, mul_two]
      · simp
      · rw [if_neg hji.not_ge, if_neg hji.not_ge, if_neg hji.not_gt, add_zero]

#print axioms gram_sym_sum

end Karman.Wake
