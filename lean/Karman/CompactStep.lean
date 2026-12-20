import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- A lower bound on the sum of two updated entries extends to the whole
sum when all other entries are unchanged and nonnegative. -/
theorem compact_step {ι : Type} [Fintype ι] (x y : ι → ℝ) (i j : ι)
    (hij : i ≠ j) (hx : ∀ k, 0 ≤ x k)
    (hpair : 0.999999999999999 * (x i + x j) ≤ y i + y j)
    (hrest : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    0.999999999999999 * (∑ k, x k) ≤ ∑ k, y k := by
  classical
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have split (f : ι → ℝ) :
      (∑ k, f k) = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
      ← Finset.add_sum_erase _ f hj, add_assoc]
  rw [split x, split y, mul_add, Finset.mul_sum]
  refine add_le_add hpair (Finset.sum_le_sum fun k hk => ?_)
  obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
  rw [← hrest k (Finset.mem_erase.mp hki).1 hkj]
  exact mul_le_of_le_one_left (hx k) (by norm_num)

#print axioms compact_step

end Karman.Wake
