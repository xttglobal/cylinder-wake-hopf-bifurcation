import Karman.PhaseAction

/-! # Time translation of a first harmonic in the energy space -/

namespace Karman.Wake
open MeasureTheory
open scoped Real

/-- A first-harmonic identity on one period determines every time translate. -/
theorem phase_trig {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace) (R : ℝ → X →L[ℝ] X)
    (hy : ∀ x, Y (rep x) ∧ waveform (rep x) = M x)
    (h : ∀ t x, ∀ᵐ y ∂spacetime, oscillatory (rep (R t x)) y = ((rep x).W (y.1+t)).u y.2)
    (v : X) (a c : Point → EuclideanSpace ℝ (Fin 2))
    (hm : ⇑(M v) =ᵐ[spacetime] fun y => Real.cos y.1 • a y.2 - Real.sin y.1 • c y.2) :
    ∀ t : ℝ, ⇑(M (R t v)) =ᵐ[spacetime] fun y =>
      Real.cos (y.1+t) • a y.2 - Real.sin (y.1+t) • c y.2 := by
  intro t
  have hp : Function.Periodic (fun r z => WithLp.toLp 2 (((rep v).W r).u z) =
      Real.cos r • a z - Real.sin r • c z) (2 * π) := by
    intro r
    funext z
    dsimp only
    rw [(hy v).1.1 r, Real.cos_periodic r, Real.sin_periodic r]
  rw [← (hy v).2] at hm
  have hs := phase_ae_shift _ hp ((waveform_ae (hy v).1).symm.trans hm) t
  rw [← (hy (R t v)).2]
  filter_upwards [waveform_ae (hy (R t v)).1, h t v, hs] with y hw ht hs'
  rw [hw, ht]
  exact hs'

#print axioms phase_trig

end Karman.Wake
