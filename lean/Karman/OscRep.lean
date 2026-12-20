import Karman.OscMeanZero
import Karman.XnormAgree

namespace Karman.Wake
open MeasureTheory

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- On the subspace with vanishing mean velocity the oscillatory norm is the
entire norm, and the energy map represents the oscillatory velocity. -/
theorem osc_rep (q : ℝ) (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace) (k : U →ₗ[ℝ] X)
    (hn : ∀ x, ‖x‖ = Xnorm q (rep x).mean + Ynorm (rep x))
    (hx : ∀ x, X₀ q (rep x).mean) (hy : ∀ x, Y (rep x) ∧ waveform (rep x) = M x)
    (hk : ∀ u, ‖k u‖ = ‖u‖) (hz : ∀ u, (rep (k u)).mean.u =ᵐ[dx] 0) :
    ∀ u, Y (rep (k u)) ∧ ‖u‖ = Ynorm (rep (k u)) ∧
      ⇑(M (k u)) =ᵐ[spacetime] fun y => WithLp.toLp 2 (oscillatory (rep (k u)) y) := by
  intro u
  obtain ⟨hu, hw⟩ := hy (k u)
  refine ⟨hu, ?_, ?_⟩
  · obtain ⟨b, hb, hn₀, hb₀, -⟩ := osc_mean_zero q (rep (k u)) hu
    have he : (rep (k u)).mean.u =ᵐ[dx] b.mean.u := by
      rw [hb₀]
      exact hz u
    rw [← hk u, hn, xnorm_agree q _ _ (hx (k u)) hb he, hn₀, zero_add]
  · rw [← hw]
    exact waveform_ae hu

#print axioms osc_rep

end Karman.Wake
