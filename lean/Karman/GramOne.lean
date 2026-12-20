import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.BigOperators

namespace Karman.Wake

/-- A Frobenius bound on the Gram error gives a relative bound on its
quadratic form when every nodal weight is at least `m > 0`. -/
theorem gram_one {ι : Type} [Fintype ι] (A : ι → ι → ℝ) (w : ι → ℝ) (x : ι → ℂ)
    (e m : ℝ) (he : 0 ≤ e) (hm : 0 < m) (hw : ∀ i, m ≤ w i)
    (ha : (∑ i, ∑ j, A i j ^ 2) ≤ e^2) :
    ‖∑ i, ∑ j, (A i j : ℂ) * star (x i) * x j‖ ≤ (e/m) * ∑ i, w i * ‖x i‖^2 := by
  calc
    _ ≤ ∑ i, ∑ j, |A i j| * (‖x i‖ * ‖x j‖) := by
      refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
      rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.star_def, Complex.norm_conj, mul_assoc]
    _ ≤ e * ∑ i, ‖x i‖^2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : ι × ι => |A p.1 p.2|) (fun p => ‖x p.1‖ * ‖x p.2‖)
      simp only [Fintype.sum_prod_type, sq_abs, mul_pow] at hcs
      refine le_of_sq_le_sq (hcs.trans ?_)
        (mul_nonneg he (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      rw [← Finset.sum_mul_sum, mul_pow, sq (∑ i, ‖x i‖^2)]
      exact mul_le_mul_of_nonneg_right ha (mul_self_nonneg _)
    _ = (e/m) * (m * ∑ i, ‖x i‖^2) := by rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']
    _ ≤ _ := by
      rw [Finset.mul_sum _ _ m]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _))
        (div_nonneg he hm.le)

#print axioms gram_one

end Karman.Wake
