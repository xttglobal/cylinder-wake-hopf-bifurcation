import Karman.FirstShift
import Karman.FourierCoeff

namespace Karman.Wake
open MeasureTheory

/-- Subtracting the two real phase directions subtracts their complex first-mode amplitude. -/
theorem phase_sub {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace) (R : ℝ → X →L[ℝ] X)
    (hy : ∀ x, Y (rep x) ∧ waveform (rep x) = M x)
    (h : ∀ t x, ∀ᵐ y ∂spacetime, oscillatory (rep (R t x)) y = ((rep x).W (y.1+t)).u y.2)
    (G : X → Jet ℂ) (hg : ∀ x, (G x).u =ᵐ[dx] firstMode (rep x))
    (v x : X) (a b : ℝ) :
    (G (x - (a • v + b • (-(R (Real.pi/2) v))))).u =ᵐ[dx]
        (G x).u - ((a:ℂ) - (b:ℂ) * Complex.I) • (G v).u := by
  rw [smul_neg, ← neg_smul]
  refine (hg _).trans ?_
  have hw := wave_sub rep M hy x v (R (Real.pi / 2) v) a (-b)
  have hs := first_sub _ _ _ _ (hy x).1 (hy v).1 (hy (R (Real.pi / 2) v)).1
    (hy (x - (a • v + (-b) • R (Real.pi / 2) v))).1 a (-b) hw
  filter_upwards [hs, first_shift rep M R hy h v, hg x, hg v] with y hsub hrot hx hv
  rw [Pi.sub_apply, Pi.smul_apply, hx, hv, hsub, hrot]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_neg]
  ring

#print axioms phase_sub

end Karman.Wake
