import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Karman.Wake

open MeasureTheory

/-- The Gram integral on the unit interval in the monomial basis of degrees below 18. -/
theorem gram_monomial (P Q : Polynomial ℝ) (hp : P.degree < 18) (hq : Q.degree < 18) :
    (∫ t in Set.Icc (0 : ℝ) 1, P.eval t * Q.eval t) =
      ∑ k ∈ Finset.range 18, P.coeff k * ∑ j ∈ Finset.range 18,
        Q.coeff j * (1 / ((k : ℝ) + j + 1)) := by
  have hd (R : Polynomial ℝ) (hr : R.degree < 18) : R.natDegree < 18 := by
    by_cases h : R = 0
    · simp [h]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h).mpr (by simpa using hr)
  have hpow (n : ℕ) : (∫ t in Set.Icc (0 : ℝ) 1, t ^ n) = 1 / ((n : ℝ) + 1) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp
  let f (k j : ℕ) (t : ℝ) := P.coeff k * (Q.coeff j * t ^ (k + j))
  have hpt (t : ℝ) : P.eval t * Q.eval t =
      ∑ k ∈ Finset.range 18, ∑ j ∈ Finset.range 18, f k j t := by
    rw [Polynomial.eval_eq_sum_range' (hd P hp), Polynomial.eval_eq_sum_range' (hd Q hq),
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [f, pow_add]
    ac_rfl
  have hint (k j : ℕ) : Integrable (f k j) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hc : Continuous (f k j) :=
      continuous_const.mul (continuous_const.mul (continuous_id.pow (k + j)))
    exact hc.integrableOn_Icc
  rw [funext hpt, integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun j _ => hint k j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint k j), Finset.mul_sum]
  simp only [f, integral_const_mul, hpow, Nat.cast_add]

#print axioms gram_monomial

end Karman.Wake
