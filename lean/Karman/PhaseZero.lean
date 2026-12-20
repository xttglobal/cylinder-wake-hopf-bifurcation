import Karman.OscMeanZero
import Karman.OscZero
import Karman.XnormAgree
import Karman.YnormAgree

namespace Karman.Wake
open MeasureTheory

/-- A state with vanishing mean velocity and vanishing waveform has zero norm. -/
theorem phase_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (q : ℝ) (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace)
    (hn : ∀ x, ‖x‖ = Xnorm q (rep x).mean + Ynorm (rep x))
    (hx : ∀ x, X₀ q (rep x).mean) (hy : ∀ x, Y (rep x) ∧ waveform (rep x) = M x) :
    ∀ x, M x = 0 → (rep x).mean.u =ᵐ[dx] 0 → x = 0 := by
  intro x hM hm
  obtain ⟨a, ha, hya, hwa⟩ := osc_zero
  obtain ⟨b, hb, hxb, hub, -⟩ := osc_mean_zero q a ha
  have hu : (rep x).mean.u =ᵐ[dx] b.mean.u := by
    rw [hub]
    exact hm
  have hw := waveform_ae (hy x).1
  rw [(hy x).2, hM, ← hwa] at hw
  have hv : oscillatory (rep x) =ᵐ[spacetime] oscillatory a := by
    filter_upwards [hw, waveform_ae ha] with y hx' ha'
    exact WithLp.toLp_injective 2 (hx'.symm.trans ha')
  apply norm_eq_zero.mp
  rw [hn, xnorm_agree q _ _ (hx x) hb hu, ynorm_agree _ _ (hy x).1 ha hv, hxb, hya, zero_add]

#print axioms phase_zero

end Karman.Wake
