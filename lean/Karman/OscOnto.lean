import Karman.OscMeanZero

namespace Karman.Wake
open MeasureTheory

/-- Every admissible oscillatory velocity is represented on the range of the lift. -/
theorem osc_onto {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup U] [Module ℝ U]
    (q : ℝ) (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace)
    (A : X →ₗ[ℝ] U) (k : U →ₗ[ℝ] X)
    (he : ∀ x, M (k (A x)) = M x)
    (hback : ∀ a : Oscillation, X₀ q a.mean → Y a →
      ∃ x, M x = waveform a ∧ (rep x).mean.u =ᵐ[dx] a.mean.u) :
    ∀ a, Y a → ∃ u, ⇑(M (k u)) =ᵐ[spacetime] fun y => WithLp.toLp 2 (oscillatory a y) := by
  intro a ha
  obtain ⟨b, hb, _, _, hy, hw⟩ := osc_mean_zero q a ha
  obtain ⟨x, hx, _⟩ := hback b hb hy
  refine ⟨A x, ?_⟩
  rw [he, hx, hw]
  exact waveform_ae ha

#print axioms osc_onto

end Karman.Wake
