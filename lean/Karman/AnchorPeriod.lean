import Karman.ProjectedPeriodic

/-! # Periodic representatives near the reference frequency -/

namespace Karman.Wake
open Filter MeasureTheory
open scoped Topology

/-- Near a positive reference frequency, the projected equation lifts every
representative with nonzero waveform to a periodic wake. -/
theorem anchor_period {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q l w : ℝ} (b : ℝ → Flow)
    (T : ℝ → X →L[ℝ] F) (B : X →L[ℝ] F) (N : X →L[ℝ] X →L[ℝ] F)
    (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace) (hw : 0 < w)
    (hy : ∀ x, Y (rep x) ∧ waveform (rep x) = M x) (hm : ∀ x, X₀ q (rep x).mean)
    (h : ∀ᶠ p in 𝓝 l, ∀ x, ∀ᵐ t ∂dτ, ∀ φ : Field ℝ, Test φ → ∃ P : F →ₗ[ℝ] ℝ, ∀ ω : ℝ,
      let a := rep x
      let v := perturb a t
      let R := fun y k => ω * a.dt t y k - lin p (b p).vel v y k + p * conv v.u v y k
      (∫ y, (R y 0 * φ y 0 + R y 1 * φ y 1) ∂dx) =
        P (T p x) + (ω - w) * P (B x) + p * P (N x x)) :
    ∀ᶠ y in 𝓝 (l, w, (0 : X)), M y.2.2 ≠ 0 →
      T y.1 y.2.2 + (y.2.1 - w) • B y.2.2 + y.1 • N y.2.2 y.2.2 = 0 →
      Periodic q y.1 y.2.1 (b y.1).vel (rep y.2.2) := by
  have hi : Tendsto id (𝓝 (l, w, (0 : X))) (𝓝 (l, w, (0 : X))) := tendsto_id
  filter_upwards [hi.fst_nhds.eventually h,
    hi.snd_nhds.fst_nhds.eventually (eventually_gt_nhds hw)] with y hp hω
  intro hn he
  refine projected_periodic (w₀ := w) (T y.1) B N y.2.2 (rep y.2.2) (b y.1).vel
    hω (hm _) (hy _).1 (hp _) ?_ he
  rwa [(hy _).2]

#print axioms anchor_period

end Karman.Wake
