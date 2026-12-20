import Karman.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section

namespace Karman.Wake
open MeasureTheory
open scoped Real

/-- The unnormalized first time Fourier coefficient of the oscillatory velocity. -/
def firstMode (a : Oscillation) (x : Point) (i : Idx) : ℂ :=
  ∫ t, Complex.exp (-(t : ℂ) * Complex.I) * ((a.W t).u x i : ℂ) ∂dτ

/-- Advancing time by `s` rotates the first coefficient by `exp (s I)`. -/
theorem first_translate (a : Oscillation) (ha : Y a) (x : Point) (i : Idx) (s : ℝ) :
    (∫ t, Complex.exp (-(t : ℂ) * Complex.I) * ((a.W (t + s)).u x i : ℂ) ∂dτ) =
      Complex.exp ((s : ℂ) * Complex.I) * firstMode a x i := by
  let f (t : ℝ) := Complex.exp (-(t : ℂ) * Complex.I) * ((a.W t).u x i : ℂ)
  have hf : Function.Periodic f (2 * π) := by
    intro t
    unfold f
    rw [ha.1 t, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show -((t : ℂ) + 2 * π) * Complex.I = -(t : ℂ) * Complex.I - 2 * π * Complex.I by ring,
      Complex.exp_periodic.sub_eq]
  have interval (g : ℝ → ℂ) : (∫ t, g t ∂dτ) = ∫ t in (0 : ℝ)..2 * π, g t := by
    rw [dτ, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by positivity)]
  have shift : (∫ t, f (t + s) ∂dτ) = firstMode a x i := by
    change (∫ t, f (t + s) ∂dτ) = ∫ t, f t ∂dτ
    rw [interval, interval, intervalIntegral.integral_comp_add_right f s, zero_add,
      add_comm (2 * π) s, hf.intervalIntegral_add_eq s 0, zero_add]
  rw [← shift, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [f]
  rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_add,
    show (s : ℂ) * Complex.I + -((t : ℂ) + s) * Complex.I = -(t : ℂ) * Complex.I by ring]

#print axioms first_translate

end Karman.Wake
