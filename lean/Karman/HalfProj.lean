import Karman.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace Karman.Wake
open MeasureTheory
open scoped Real

/-- A half-period time shift negates the first Fourier projection. -/
theorem half_proj {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : F →L[ℝ] ℂ) (U : ℝ → F →L[ℝ] F)
    (data : ∃ g : F → ℝ → ℂ, (∀ y, Function.Periodic (g y) (2 * π)) ∧
      (∀ y, P y = ∫ t, Complex.exp (-(t : ℂ) * Complex.I) * g y t ∂dτ) ∧
      (∀ y, ∀ᵐ t ∂dτ, g (U π y) t = g y (t + π))) :
    ∀ y, P (U π y) = -P y := by
  obtain ⟨g, hg, hP, hshift⟩ := data
  intro y
  let e (t : ℝ) := Complex.exp (-(t : ℂ) * Complex.I)
  have he : Function.Antiperiodic e π := by
    intro t
    unfold e
    rw [Complex.ofReal_add, neg_add]
    exact Complex.exp_mul_I_antiperiodic.neg (-(t : ℂ))
  let f (t : ℝ) := e t * g y t
  have hf : Function.Periodic f (2 * π) := he.periodic_two_mul.mul (hg y)
  have shift : (∫ t, f (t + π) ∂dτ) = ∫ t, f t ∂dτ := by
    simp only [dτ, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show 0 ≤ 2 * π by positivity)]
    rw [intervalIntegral.integral_comp_add_right f π, zero_add, add_comm (2 * π) π,
      hf.intervalIntegral_add_eq π 0, zero_add]
  rw [hP (U π y), hP y]
  change (∫ t, e t * g (U π y) t ∂dτ) = -(∫ t, f t ∂dτ)
  rw [← shift, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hshift y] with t ht
  dsimp only [f]
  rw [ht, he t, neg_mul, neg_neg]

#print axioms half_proj

end Karman.Wake
