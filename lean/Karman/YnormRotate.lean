import Karman.TimeShiftMem
import Karman.TimeShiftY
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Invariance of the oscillation norm under a change of time origin -/

namespace Karman.Wake
open MeasureTheory
open scoped Real ENNReal

/-- The spacetime L² norm of a periodic field is independent of the time origin. -/
theorem time_shift_lpNorm (f : ℝ → Field ℝ) (hp : Function.Periodic f (2 * π))
    (hf : MemLp (joint f) 2 spacetime) (θ : ℝ) :
    lpNorm (joint fun t => f (t + θ)) 2 spacetime = lpNorm (joint f) 2 spacetime := by
  letI : SFinite dτ := by unfold dτ; infer_instance
  letI : SFinite dx := by unfold dx; infer_instance
  let E (v : Field ℝ) := ∫ x, ‖v x‖ ^ (2 : ℝ≥0∞).toReal ∂dx
  have slice (g : ℝ → Field ℝ) (hg : MemLp (joint g) 2 spacetime) :
      (∫ y, ‖joint g y‖ ^ (2 : ℝ≥0∞).toReal ∂spacetime) = ∫ t, E (g t) ∂dτ :=
    integral_prod (μ := dτ) (ν := dx) _ (hg.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  have shift (u : ℝ → ℝ) (hu : Function.Periodic u (2 * π)) :
      (∫ t, u (t + θ) ∂dτ) = ∫ t, u t ∂dτ := by
    simp only [dτ, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show 0 ≤ 2 * π by positivity)]
    rw [intervalIntegral.integral_comp_add_right u θ, zero_add, add_comm (2 * π) θ,
      hu.intervalIntegral_add_eq θ 0, zero_add]
  have hs := time_shift_mem f hp hf θ
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hs.1,
    lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf.1, slice _ hs, slice _ hf,
    shift (fun t => E (f t)) (hp.comp E)]

/-- All terms in the oscillation norm are invariant under the same time shift. -/
theorem ynorm_rotate (a : Oscillation) (ha : Y a) (θ : ℝ) :
    Ynorm (timeShift a θ) = Ynorm a := by
  obtain ⟨hW, hdt, -, hu, ht, hd, hdd, -⟩ := ha
  unfold Ynorm
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl ?_)
  · exact time_shift_lpNorm (fun t => (a.W t).u) (hW.comp Jet.u) hu θ
  · exact time_shift_lpNorm a.dt hdt ht θ
  · intro i _
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
    · exact time_shift_lpNorm (fun t => (a.W t).d i) (hW.comp fun v => v.d i) (hd i) θ
    · intro j _
      exact time_shift_lpNorm (fun t => (a.W t).dd i j) (hW.comp fun v => v.dd i j) (hdd i j) θ

#print axioms time_shift_lpNorm
#print axioms ynorm_rotate

end Karman.Wake
