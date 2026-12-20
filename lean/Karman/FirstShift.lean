import Karman.FourierLine
import Karman.PhysicalEnergy

/-! # Time shifts and real linear combinations of oscillatory velocities -/

namespace Karman.Wake
open MeasureTheory

/-- A quarter-period advance of the velocity multiplies its first mode by `I`. -/
theorem first_shift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace) (R : ℝ → X →L[ℝ] X)
    (hy : ∀ x, Y (rep x) ∧ waveform (rep x) = M x)
    (h : ∀ t x, ∀ᵐ y ∂spacetime, oscillatory (rep (R t x)) y = ((rep x).W (y.1+t)).u y.2)
    (x : X) :
    firstMode (rep (R (Real.pi/2) x)) =ᵐ[dx] Complex.I • firstMode (rep x) := by
  letI : SFinite dτ := by unfold dτ; infer_instance
  letI : SFinite dx := by unfold dx; infer_instance
  have hs := h (Real.pi / 2) x
  unfold spacetime at hs
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs)] with a ha
  funext i
  have ht := first_translate (rep x) (hy x).1 a i (Real.pi / 2)
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I] at ht
  refine Eq.trans ?_ ht
  unfold firstMode
  refine integral_congr_ae ?_
  filter_upwards [ha] with t hta
  exact congrArg (fun v : Idx → ℝ => Complex.exp (-(t : ℂ) * Complex.I) * (v i : ℂ)) hta

/-- Pull a real linear combination of energy-space waveforms back to representatives. -/
theorem wave_sub {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace)
    (hy : ∀ x, Y (rep x) ∧ waveform (rep x) = M x)
    (x y z : X) (p q : ℝ) :
    ∀ᵐ a ∂spacetime, oscillatory (rep (x - (p • y + q • z))) a =
      oscillatory (rep x) a - (p • oscillatory (rep y) a + q • oscillatory (rep z) a) := by
  have hw (v : X) : ⇑(M v) =ᵐ[spacetime] fun a => WithLp.toLp 2 (oscillatory (rep v) a) := by
    rw [← (hy v).2]
    exact waveform_ae (hy v).1
  have hd := hw (x - (p • y + q • z))
  rw [map_sub, map_add, map_smul, map_smul] at hd
  filter_upwards [hd, hw x, hw y, hw z,
    Lp.coeFn_sub (M x) (p • M y + q • M z), Lp.coeFn_add (p • M y) (q • M z),
    Lp.coeFn_smul p (M y), Lp.coeFn_smul q (M z)] with a ha hx hy' hz hs hadd hp hq
  rw [hs, Pi.sub_apply, hadd, Pi.add_apply, hp, hq, Pi.smul_apply, Pi.smul_apply,
    hx, hy', hz] at ha
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => WithLp.ofLp v) ha.symm

#print axioms first_shift
#print axioms wave_sub

end Karman.Wake
