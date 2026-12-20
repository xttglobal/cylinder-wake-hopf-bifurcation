import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- Combine the two second-derivative and two first-derivative bounds
with the weights for the compact mode in `../karmanhopf/notes/mode.md`. -/
theorem compact_weight {ι : Type} [Fintype ι] (p q x y : ι → ℝ)
    (P Q X Y d : ℝ)
    (hp : (∑ i, p i) ≤ d^2 * P) (hq : (∑ i, q i) ≤ d^2 * Q)
    (hx : (∑ i, x i) ≤ d^2 * X) (hy : (∑ i, y i) ≤ d^2 * Y) :
    (∑ i, 64 * (2 * (p i + q i) + 0.035 * (x i + y i))) ≤
      d^2 * (64 * (2 * (P + Q) + 0.035 * (X + Y))) := by
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  calc
    _ ≤ 64 * (2 * (d^2 * P + d^2 * Q) + 0.035 * (d^2 * X + d^2 * Y)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hp hq) (by norm_num))
          (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num))) (by norm_num)
    _ = _ := by ring

#print axioms compact_weight

end Karman.Wake
