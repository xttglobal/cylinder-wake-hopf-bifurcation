import Karman.RotateEnergy

/-! # The phase action on physical waveforms -/

namespace Karman.Wake
open MeasureTheory Set
open scoped Real

/-- The countably many translates by whole periods share a single exceptional
null set, so we can choose the translate that returns each time to the period. -/
theorem phase_ae_shift (P : ℝ → Point → Prop) (hp : Function.Periodic P (2 * π))
    (h : ∀ᵐ y ∂spacetime, P y.1 y.2) (t : ℝ) :
    ∀ᵐ y ∂spacetime, P (y.1 + t) y.2 := by
  letI : SFinite dx := by unfold dx; infer_instance
  rw [spacetime, dτ, Measure.restrict_prod_eq_prod_univ] at h ⊢
  have h₀ : ∀ᵐ y ∂(volume : Measure ℝ).prod dx, y.1 ∈ Icc 0 (2 * π) → P y.1 y.2 := by
    filter_upwards [ae_imp_of_ae_restrict h] with y hy using fun hmem => hy ⟨hmem, mem_univ _⟩
  have hall : ∀ᵐ y ∂(volume : Measure ℝ).prod dx, ∀ n : ℤ,
      y.1 + (t - n • (2 * π)) ∈ Icc 0 (2 * π) → P (y.1 + (t - n • (2 * π))) y.2 := by
    refine ae_all_iff.mpr fun n => ?_
    exact ((measurePreserving_add_right (volume : Measure ℝ) (t - n • (2 * π))).prod
      (MeasurePreserving.id dx)).quasiMeasurePreserving.ae h₀
  apply ae_restrict_of_ae
  filter_upwards [hall] with y hy
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2 * π by positivity) (y.1 + t) 0
  rw [zero_add] at hn
  specialize hy n
  rw [← add_sub_assoc, hp.sub_zsmul_eq] at hy
  exact hy ⟨hn.1, hn.2.le⟩

/-- Realizing time translation on representatives suffices for the norm and
composition laws after passing to the energy space. -/
theorem phase_action {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace) (R : ℝ → X → X)
    (hy : ∀ x, Y (rep x) ∧ waveform (rep x) = M x)
    (h : ∀ t x, ∀ᵐ y ∂spacetime, oscillatory (rep (R t x)) y =
      ((rep x).W (y.1+t)).u y.2) :
    (∀ t x, ‖M (R t x)‖ = ‖M x‖) ∧ (∀ t s x, M (R t (R s x)) = M (R (t+s) x)) := by
  constructor
  · intro t x
    rw [← (hy (R t x)).2, ← (hy x).2]
    exact rotate_energy _ _ (hy x).1 (hy (R t x)).1 t (h t x)
  intro t s x
  have hp : Function.Periodic (fun r z => ((rep (R s x)).W r).u z =
      ((rep x).W (r + s)).u z) (2 * π) := by
    intro r
    funext z
    dsimp only
    rw [(hy (R s x)).1.1 r, add_right_comm r (2 * π) s, (hy x).1.1 (r + s)]
  have hs := phase_ae_shift _ hp (h s x) t
  rw [← (hy (R t (R s x))).2, ← (hy (R (t+s) x)).2]
  apply Lp.ext
  filter_upwards [waveform_ae (hy (R t (R s x))).1, waveform_ae (hy (R (t+s) x)).1,
    h t (R s x), hs, h (t+s) x] with y ha hb ht hs' hts
  rw [ha, hb, ht, hs', hts, add_assoc]

#print axioms phase_ae_shift
#print axioms phase_action

end Karman.Wake

