import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

namespace Karman.Wake

open MeasureTheory

/-- The two incident products share a single pointwise squared norm factor. -/
theorem inc_rot_product {α : Type} [MeasurableSpace α] (μ : Measure α)
    (w z a b : α → ℝ) (U R : ℝ)
    (h : ∀ᵐ t ∂μ, |w t| ≤ 0.052 ∧ |z t| ≤ 0.00016)
    (hi : Integrable (fun t => (a t)^2 + (b t)^2) μ)
    (hu : (∫ t, (a t)^2 + (b t)^2 ∂μ) ≤ U^2) (hp : 0 ≤ U)
    (hr : R^2 ≤ ∫ t, (w t*a t-z t*b t)^2 + (z t*a t+w t*b t)^2 ∂μ) :
    R ≤ Real.sqrt (0.052^2 + 0.00016^2) * U := by
  have hc : 0 ≤ (0.052:ℝ)^2 + 0.00016^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine le_of_sq_le_sq (hr.trans ?_) (mul_nonneg (Real.sqrt_nonneg _) hp)
  rw [mul_pow, Real.sq_sqrt hc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hc)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · exact ae_of_all _ fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  · filter_upwards [h] with t ht
    calc
      _ = ((w t)^2 + (z t)^2) * ((a t)^2 + (b t)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (add_le_add (sq_le_sq.mpr (ht.1.trans (le_abs_self _)))
          (sq_le_sq.mpr (ht.2.trans (le_abs_self _))))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))

#print axioms inc_rot_product

end Karman.Wake
