import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- The final inflation covers the assumed errors in the weights, squared
coefficient differences and weighted sum in the compact mode comparison. -/
theorem compact_float {ι : Type} [Fintype ι]
    (d W x y w : ι → ℝ) (b u : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hW : ∀ i, W i ≤ 1.000000000001 * w i)
    (hd : ∀ i, d i ^ 2 ≤ 1.000000000001 * (x i ^ 2 + y i ^ 2))
    (hs : (∑ i, w i * (x i ^ 2 + y i ^ 2)) ≤ 1.00000001 * b)
    (hu : 1.0000009 * b ≤ u) :
    (∑ i, d i ^ 2 * W i) ≤ u := by
  have hb : 0 ≤ b := by
    apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 1.00000001 by norm_num)
    exact le_trans (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw i) (add_nonneg (sq_nonneg _) (sq_nonneg _))) hs
  calc
    _ ≤ 1.000000000001 ^ 2 * (∑ i, w i * (x i ^ 2 + y i ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc
        _ ≤ d i ^ 2 * (1.000000000001 * w i) :=
          mul_le_mul_of_nonneg_left (hW i) (sq_nonneg _)
        _ ≤ (1.000000000001 * (x i ^ 2 + y i ^ 2)) * (1.000000000001 * w i) :=
          mul_le_mul_of_nonneg_right (hd i) (mul_nonneg (by norm_num) (hw i))
        _ = _ := by simp only [sq]; ac_rfl
    _ ≤ 1.000000000001 ^ 2 * (1.00000001 * b) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ 1.0000009 * b := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) hb
    _ ≤ u := hu

#print axioms compact_float

end Karman.Wake
