import Karman.PhysicalEnergy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Squared mass of the real first harmonic over one period. -/

open MeasureTheory

namespace Karman.Wake

/-- The mixed term integrates to zero for arbitrary real and imaginary parts. -/
theorem harmonic_mass {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b : H) :
    (∫ t, ‖Real.cos t • a - Real.sin t • b‖^2 ∂dτ) = Real.pi * (‖a‖^2 + ‖b‖^2) := by
  have expand (t : ℝ) :
      ‖Real.cos t • a - Real.sin t • b‖^2 =
        ‖a‖^2 * Real.cos t^2 + ‖b‖^2 * Real.sin t^2 -
          (2 * inner ℝ a b) * (Real.sin t * Real.cos t) := by
    simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hc : IntervalIntegrable (fun t => ‖a‖^2 * Real.cos t^2) volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _).const_mul _
  have hs : IntervalIntegrable (fun t => ‖b‖^2 * Real.sin t^2) volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.pow 2).intervalIntegrable _ _).const_mul _
  have hsc : IntervalIntegrable (fun t => (2 * inner ℝ a b) * (Real.sin t * Real.cos t))
      volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _).const_mul _
  rw [dτ, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show 0 ≤ 2 * Real.pi by positivity)]
  simp_rw [expand]
  rw [intervalIntegral.integral_sub (hc.add hs) hsc, intervalIntegral.integral_add hc hs]
  simp only [intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
    integral_sin_mul_cos₁, Real.sin_zero, Real.sin_two_pi]
  ring

#print axioms harmonic_mass

/-- The spacetime energy of the first harmonic, expressed in spatial coordinates. -/
theorem first_harmonic_norm (v : EnergySpace) (a b : Point → EuclideanSpace ℝ (Fin 2))
    (ha : MemLp a 2 dx) (hb : MemLp b 2 dx)
    (hv : ⇑v =ᵐ[spacetime] fun y => Real.cos y.1 • a y.2 - Real.sin y.1 • b y.2) :
    ‖v‖ ^ 2 = Real.pi * (∫ x, ‖a x‖^2 + ‖b x‖^2 ∂dx) := by
  letI : SFinite dτ := by unfold dτ; infer_instance
  letI : SFinite dx := by unfold dx; infer_instance
  let f := fun y : ℝ × Point => Real.cos y.1 • a y.2 - Real.sin y.1 • b y.2
  have hf : MemLp f 2 spacetime := MemLp.ae_eq hv (Lp.memLp v)
  have hi : Integrable (fun y => ‖f y‖ ^ 2) (dτ.prod dx) := hf.norm.integrable_sq
  calc
    ‖v‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂spacetime := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv] with y hy
      rw [real_inner_self_eq_norm_sq, hy]
    _ = ∫ x, ∫ t, ‖f (t, x)‖ ^ 2 ∂dτ ∂dx := integral_prod_symm _ hi
    _ = ∫ x, Real.pi * (‖a x‖^2 + ‖b x‖^2) ∂dx := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => harmonic_mass (a x) (b x))
    _ = _ := integral_const_mul _ _

#print axioms first_harmonic_norm

end Karman.Wake
