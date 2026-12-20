import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

namespace Karman.Wake

/-- Compose the two relative quadrature errors for a nonnegative weighted sum. -/
theorem gram_two {ι : Type} [Fintype ι] (w A B : ι → ℝ) (s t e m M q : ℝ)
    (hm : 0 < m) (hM : m ≤ M) (he : 0 ≤ e)
    (hw : ∀ i, 0 ≤ w i) (hB : ∀ i, 0 ≤ B i)
    (h1 : |s - ∑ i, w i * A i| ≤ (e / m) * ∑ i, w i * A i)
    (h2 : ∀ i, |A i - B i| ≤ (e / m) * B i)
    (ht : t = ∑ i, w i * B i) (hq : e * (2 * M + e) / m ^ 2 ≤ q) :
    |s - t| ≤ q * t := by
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hB i)
  let a := ∑ i, w i * A i
  have hdiff : |a - t| ≤ (e / m) * t := by
    unfold a
    rw [ht, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw i), mul_left_comm (e / m)]
    exact mul_le_mul_of_nonneg_left (h2 i) (hw i)
  have ha : a ≤ (e / m) * t + t :=
    sub_le_iff_le_add.mp ((le_abs_self _).trans hdiff)
  calc
    |s - t| ≤ |s - a| + |a - t| := abs_sub_le s a t
    _ ≤ e / m * (e / m * t + t) + e / m * t :=
      add_le_add (h1.trans (mul_le_mul_of_nonneg_left ha (div_nonneg he hm.le))) hdiff
    _ = e * (2 * m + e) / m ^ 2 * t := by field_simp; ring
    _ ≤ e * (2 * M + e) / m ^ 2 * t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hM zero_le_two)
          le_rfl) he) (sq_nonneg m)) ht0
    _ ≤ q * t := mul_le_mul_of_nonneg_right hq ht0

#print axioms gram_two

end Karman.Wake
