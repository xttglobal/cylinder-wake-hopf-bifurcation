import Karman.PhaseAction

/-! # Recovering full perturbations from a phase orbit -/

namespace Karman.Wake
open MeasureTheory
open scoped Real

/-- If the mean and the waveform represent a positive-energy perturbation, every
phase is nonzero and translating it back recovers the full velocity. -/
theorem reverse_phase {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace) (R : ℝ → X →L[ℝ] X)
    (hy : ∀ x, Y (rep x) ∧ waveform (rep x) = M x)
    (h : ∀ t x, ∀ᵐ y ∂spacetime, oscillatory (rep (R t x)) y = ((rep x).W (y.1+t)).u y.2)
    (hm : ∀ t x, (rep (R t x)).mean.u =ᵐ[dx] (rep x).mean.u)
    (u : Oscillation) (hu : Y u) (hk : 0 < K u) (x : X)
    (he : M x = waveform u) (ha : (rep x).mean.u =ᵐ[dx] u.mean.u) :
    ∀ t, R t x ≠ 0 ∧ Translate u (rep (R t x)) := by
  intro t
  constructor
  · intro hz
    have hn := (phase_action rep M (fun s z => R s z) hy h).1 t x
    rw [hz, map_zero, norm_zero, he] at hn
    rw [physical_energy hu, ← hn, zero_pow (by decide), zero_div] at hk
    exact lt_irrefl _ hk
  refine ⟨-t, ?_⟩
  have hp : Function.Periodic (fun r z => ((rep (R t x)).W r).u z =
      ((rep x).W (r + t)).u z) (2 * π) := by
    intro r
    funext z
    dsimp only
    rw [(hy (R t x)).1.1 r, add_right_comm r (2 * π) t, (hy x).1.1 (r + t)]
  have hs := phase_ae_shift _ hp (h t x) (-t)
  have hw := waveform_ae (hy x).1
  rw [(hy x).2, he] at hw
  have hv : ∀ᵐ y ∂dτ.prod dx, (u.W y.1).u y.2 = ((rep (R t x)).W (y.1 + -t)).u y.2 := by
    filter_upwards [hs, hw, waveform_ae hu] with y hshift hx hu'
    rw [hshift, add_assoc, neg_add_cancel, add_zero]
    exact WithLp.toLp_injective 2 (hu'.symm.trans hx)
  letI : SFinite dx := by unfold dx; infer_instance
  filter_upwards [Measure.ae_ae_of_ae_prod hv] with s hs'
  filter_upwards [hs', (hm t x).trans ha] with z hz hm'
  exact congrArg₂ (· + ·) hm'.symm hz

#print axioms reverse_phase

end Karman.Wake
