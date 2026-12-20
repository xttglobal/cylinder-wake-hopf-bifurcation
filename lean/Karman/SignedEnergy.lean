import Karman.Energy
import Karman.HarmonicMass

/-! Kinetic energy of the signed Galdi family in squared amplitude. -/

open Filter MeasureTheory
open scoped Topology

namespace Karman.Wake

/-- Differentiate the waveform in signed amplitude. The first harmonic fixes the
derivative of the energy with respect to squared amplitude at the origin. -/
theorem signed_energy {P : ℝ → Oscillation} {p : ℝ} (v : EnergySpace)
    (a b : Point → EuclideanSpace ℝ (Fin 2)) (ha : MemLp a 2 dx) (hb : MemLp b 2 dx)
    (hv : ⇑v =ᵐ[spacetime] fun y => Real.cos y.1 • a y.2 - Real.sin y.1 • b y.2)
    (hn : (∫ x, ‖a x‖^2 + ‖b x‖^2 ∂dx) = p^2)
    (hy : ∀ᶠ x in 𝓝 (0:ℝ), Y (P x))
    (h0 : waveform (P 0) = 0) (hd : HasDerivAt (waveform ∘ P) v 0) :
    ∃ E : ℝ → ℝ, E 0 = 0 ∧ HasDerivAt E (p^2/4) 0 ∧
      ∀ᶠ s in 𝓝[≥] (0:ℝ), K ((P ∘ Real.sqrt) s) = E s := by
  apply energy_derivative (P := P ∘ Real.sqrt) (p := p)
  · rw [Function.comp_apply, Real.sqrt_zero, physical_energy hy.self_of_nhds, h0]
    simp
  refine energy_limit (V := waveform ∘ P) (p := p) ?_ h0 hd ?_
  · have hs := Real.continuous_sqrt.tendsto (0 : ℝ)
    rw [Real.sqrt_zero] at hs
    filter_upwards [(hs.eventually hy).filter_mono nhdsWithin_le_nhds] with s hsY
    exact physical_energy hsY
  · rw [first_harmonic_norm v a b ha hb hv, hn]

#print axioms signed_energy

end Karman.Wake
