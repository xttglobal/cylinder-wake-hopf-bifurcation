import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Karman.Wake

open MeasureTheory

/-- Integrate the sixth-power estimate over the slices using a uniform bound
on their squared norms. -/
theorem inc_slice_energy (d z f : ℝ → ℝ) (B Z U : ℝ)
    (hd : ∀ᵐ t ∂volume, (d t)^2 ≤ B^2)
    (hf : ∀ᵐ t ∂volume, f t ≤ (d t)^4*(z t)^2)
    (hi : Integrable f) (hj : Integrable (fun t => (z t)^2))
    (hz : (∫ t, (z t)^2) ≤ Z^2) (hu : U^6 ≤ ∫ t, f t) :
    U^6 ≤ B^4*Z^2 := by
  calc
    U^6 ≤ ∫ t, f t := hu
    _ ≤ ∫ t, B^4 * (z t)^2 := by
      apply integral_mono_ae hi (hj.const_mul _)
      filter_upwards [hd, hf] with t hdt hft
      have h4 : (d t)^4 ≤ B^4 := by
        simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg (d t)) hdt 2
      exact hft.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg (z t)))
    _ = B^4 * ∫ t, (z t)^2 := integral_const_mul _ _
    _ ≤ B^4 * Z^2 := mul_le_mul_of_nonneg_left hz (by positivity)

/-- On one slice, bound four of the six factors by the pointwise estimate
and integrate the remaining square. -/
theorem inc_slice_six (g : ℝ → ℝ) (d z : ℝ)
    (h : ∀ᵐ x ∂volume, g x ^ 2 ≤ d*z)
    (hi : Integrable (fun x => g x ^ 2)) (hd : (∫ x, g x ^ 2) ≤ d^2) :
    (∫ x, g x ^ 6) ≤ d^4*z^2 := by
  calc
    (∫ x, g x ^ 6) ≤ ∫ x, (d*z)^2 * g x ^ 2 := by
      refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
      · exact ae_of_all _ fun x => show 0 ≤ g x ^ 6 by positivity
      · filter_upwards [h] with x hx
        calc
          g x ^ 6 = (g x ^ 2)^2 * g x ^ 2 := by ring
          _ ≤ (d*z)^2 * g x ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (sq_nonneg (g x)) hx 2) (sq_nonneg (g x))
    _ = (d*z)^2 * ∫ x, g x ^ 2 := integral_const_mul _ _
    _ ≤ (d*z)^2 * d^2 := mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _ = d^4*z^2 := by ring

#print axioms inc_slice_energy
#print axioms inc_slice_six

end Karman.Wake
