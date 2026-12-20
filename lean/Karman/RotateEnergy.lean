import Karman.PhysicalEnergy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Phase invariance of the spacetime waveform norm -/

namespace Karman.Wake
open MeasureTheory
open scoped Real

/-- A time shift of the oscillatory velocity preserves its full-period L² norm. -/
theorem rotate_energy (a b : Oscillation) (ha : Y a) (hb : Y b) (t : ℝ)
    (h : ∀ᵐ y ∂spacetime, oscillatory b y = (a.W (y.1+t)).u y.2) :
    ‖waveform b‖ = ‖waveform a‖ := by
  letI : SFinite dτ := by unfold dτ; infer_instance
  letI : SFinite dx := by unfold dx; infer_instance
  let E (c : Oscillation) (s : ℝ) := ∫ x, sq ((c.W s).u x) ∂dx
  have energy (c : Oscillation) (hc : Y c) : K c = (∫ s, E c s ∂dτ) / (4 * π) := by
    have hi := memLp_pi_iff.mp hc.2.2.2.1
    have hsq : Integrable (fun y => sq (oscillatory c y)) (dτ.prod dx) :=
      (hi 0).integrable_sq.add (hi 1).integrable_sq
    exact congrArg (fun r : ℝ => r / (4 * π)) (integral_prod _ hsq)
  have hp : Function.Periodic (E a) (2 * π) := fun s =>
    congrArg (fun v : Jet ℝ => ∫ x, sq (v.u x) ∂dx) (ha.1 s)
  have hshift : (∫ s, E b s ∂dτ) = ∫ s, E a (s + t) ∂dτ := by
    refine integral_congr_ae ?_
    unfold spacetime at h
    filter_upwards [Measure.ae_ae_of_ae_prod h] with s hs
    refine integral_congr_ae ?_
    filter_upwards [hs] with x hx
    exact congrArg sq hx
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← div_left_inj' (show 4 * π ≠ 0 by positivity), ← physical_energy hb,
    ← physical_energy ha, energy b hb, energy a ha, hshift]
  apply congrArg (fun r : ℝ => r / (4 * π))
  simp only [dτ, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show 0 ≤ 2 * π by positivity)]
  rw [intervalIntegral.integral_comp_add_right (E a) t, zero_add, add_comm (2 * π) t]
  simpa only [zero_add] using hp.intervalIntegral_add_eq t 0

#print axioms rotate_energy

end Karman.Wake
