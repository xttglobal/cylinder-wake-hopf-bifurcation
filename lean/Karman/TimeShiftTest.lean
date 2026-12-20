import Karman.Statement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace Karman.Wake
open MeasureTheory
open scoped ContDiff Real

/-- Translation preserves the zero mean and the weak derivative tested on the time circle. -/
theorem time_shift_test (f g : ℝ → Idx → ℝ) (hf : Function.Periodic f (2 * π))
    (hg : Function.Periodic g (2 * π))
    (h : (∫ t, f t ∂dτ) = 0 ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Function.Periodic φ (2 * π) →
      (∫ t, deriv φ t • f t ∂dτ) = -(∫ t, φ t • g t ∂dτ)) (θ : ℝ) :
    (∫ t, f (t + θ) ∂dτ) = 0 ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Function.Periodic φ (2 * π) →
      (∫ t, deriv φ t • f (t + θ) ∂dτ) = -(∫ t, φ t • g (t + θ) ∂dτ) := by
  have shift (u : ℝ → Idx → ℝ) (hu : Function.Periodic u (2 * π)) :
      (∫ t, u (t + θ) ∂dτ) = ∫ t, u t ∂dτ := by
    simp only [dτ, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show 0 ≤ 2 * π by positivity)]
    rw [intervalIntegral.integral_comp_add_right u θ, zero_add, add_comm (2 * π) θ,
      hu.intervalIntegral_add_eq θ 0, zero_add]
  refine ⟨(shift f hf).trans h.1, ?_⟩
  intro φ hφ hp
  have hd : Function.Periodic (deriv φ) (2 * π) := by
    intro t
    rw [← deriv_comp_add_const φ (2 * π) t, hp.funext]
  have pair (a : ℝ → ℝ) (ha : Function.Periodic a (2 * π))
      (u : ℝ → Idx → ℝ) (hu : Function.Periodic u (2 * π)) :
      (∫ t, a t • u (t + θ) ∂dτ) = ∫ t, a (t - θ) • u t ∂dτ := by
    have hau : Function.Periodic (fun t => a (t - θ) • u t) (2 * π) :=
      fun t => congrArg₂ (· • ·) (ha.sub_const θ t) (hu t)
    simpa only [add_sub_cancel_right] using shift _ hau
  rw [pair _ hd f hf, pair _ hp g hg]
  have hs : ContDiff ℝ ∞ (fun t => φ (t - θ)) :=
    hφ.comp (contDiff_id.sub (contDiff_const (c := θ)))
  simpa only [deriv_comp_sub_const] using h.2 _ hs (hp.sub_const θ)

#print axioms time_shift_test

end Karman.Wake
