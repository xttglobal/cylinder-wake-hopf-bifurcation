import Karman.CompactMoment
import Mathlib.Topology.Algebra.Polynomial

namespace Karman.Wake

open MeasureTheory

/-- A pointwise upper bound for the weight controls the product of two cell moments. -/
theorem compact_tensor (P Q : Polynomial ℝ) (hp : P.degree < 18) (hq : Q.degree < 18)
    (r : ℝ → ℝ) (hr : Continuous r) (m : ℝ) (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, r t ≤ m)
    (d : ℝ) :
    (∫ t in Set.Icc (0 : ℝ) 1, ∫ u in Set.Icc (0 : ℝ) 1,
      d ^ 2 * (r t * P.eval t ^ 2) * Q.eval u ^ 2) ≤
      d ^ 2 * (m * compactMoment P) * compactMoment Q := by
  obtain ⟨heq, hnonneg⟩ := compact_moment Q hq
  simp only [integral_const_mul, integral_mul_const, heq]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg d)) hnonneg
  rw [← (compact_moment P hp).1, ← integral_const_mul]
  refine setIntegral_mono_on (hr.mul (P.continuous.pow 2)).integrableOn_Icc
    (continuous_const.mul (P.continuous.pow 2)).integrableOn_Icc measurableSet_Icc ?_
  exact fun t ht => mul_le_mul_of_nonneg_right (hm t ht) (sq_nonneg (P.eval t))

#print axioms compact_tensor

end Karman.Wake
