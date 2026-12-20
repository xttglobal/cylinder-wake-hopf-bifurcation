import Karman.XnormAgree
import Karman.YnormAgree
import Karman.YnormRotate
import Karman.ReversePhase
import Karman.TimeShiftTest

namespace Karman.Wake
open MeasureTheory

/-- A state representing a given mean and waveform retains their combined norm
throughout its phase orbit. -/
theorem phase_size {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (q : ℝ) (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace) (R : ℝ → X →L[ℝ] X)
    (hy : ∀ x, Y (rep x) ∧ waveform (rep x) = M x)
    (hx : ∀ x, X₀ q (rep x).mean)
    (hn : ∀ x, ‖x‖ = Xnorm q (rep x).mean + Ynorm (rep x))
    (hs : ∀ t x, ∀ᵐ y ∂spacetime, oscillatory (rep (R t x)) y = ((rep x).W (y.1+t)).u y.2)
    (hm : ∀ t x, (rep (R t x)).mean.u =ᵐ[dx] (rep x).mean.u)
    (a : Oscillation) (ha : X₀ q a.mean) (hb : Y a) (x : X)
    (he : M x = waveform a) (hu : (rep x).mean.u =ᵐ[dx] a.mean.u) :
    ∀ t, ‖R t x‖ ≤ 1 * (Xnorm q a.mean + Ynorm a) := by
  have hw := waveform_ae (hy x).1
  rw [(hy x).2, he] at hw
  have hv : oscillatory (rep x) =ᵐ[spacetime] oscillatory a := by
    filter_upwards [hw, waveform_ae hb] with y hx' ha'
    exact WithLp.toLp_injective 2 (hx'.symm.trans ha')
  intro t
  have ht := time_shift_y (rep x) (hy x).1 t time_shift_mem time_shift_test
  rw [hn, one_mul, xnorm_agree q _ _ (hx (R t x)) ha ((hm t x).trans hu),
    ynorm_agree _ _ (hy (R t x)).1 ht (hs t x), ynorm_rotate _ (hy x).1 t,
    ynorm_agree _ _ (hy x).1 hb hv]

#print axioms phase_size

end Karman.Wake
