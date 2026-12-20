import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Karman.Wake

open MeasureTheory

/-- In an isometric L² representation, a uniform velocity bound controls
the operator norm of multiplication by that velocity. -/
theorem inc_velocity_sup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type} [MeasurableSpace α] (μ : Measure α) (u : E → α → ℝ)
    (A : E →L[ℝ] E) (w : α → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ x, |w x| ≤ c)
    (hi : ∀ f, Integrable (fun x => u f x ^ 2) μ)
    (hu : ∀ f, (∫ x, u f x ^ 2 ∂μ) = ‖f‖^2)
    (ha : ∀ f, ∀ᵐ x ∂μ, u (A f) x = w x * u f x) :
    ‖A‖ ≤ c := by
  refine A.opNorm_le_bound hc fun f => le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg f))
  rw [mul_pow, ← hu (A f), ← hu f, ← integral_const_mul]
  refine integral_mono_ae (hi (A f)) ((hi f).const_mul (c ^ 2)) ?_
  filter_upwards [ha f] with x hx
  change u (A f) x ^ 2 ≤ c ^ 2 * u f x ^ 2
  rw [hx, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hw x).trans (le_abs_self c))) (sq_nonneg _)

#print axioms inc_velocity_sup

end Karman.Wake
