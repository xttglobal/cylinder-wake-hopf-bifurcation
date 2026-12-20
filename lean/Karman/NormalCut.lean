import Karman.AmplitudeCut
import Karman.PhaseNorm

/-! Simultaneous control of the frequency, phase amplitude and normalized state. -/

open MeasureTheory

namespace Karman.Wake

/-- Shrink the physical neighborhood so the reverse representation lies in
the prescribed neighborhood of the normalized equation. -/
theorem normal_cut {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ℝ → X →L[ℝ] Y) (B : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y)
    (v : X) (l w : ℝ) (ι : Z →L[ℝ] X) (q : ℝ) (b : ℝ → Flow) (rep : X → Oscillation)
    (φ ψ : EnergySpace →L[ℝ] ℝ) (r K : ℝ) (hr : 0 < r) (hk : 0 < K)
    (rev : ∀ t f u, |t-l| < r → size q w f u < r → Periodic q t f (b t).vel u →
      ∃ (x θ : ℝ) (z : Z), 0 ≤ x ∧ φ (waveform u) = x * Real.cos θ ∧
      ψ (waveform u) = x * Real.sin θ ∧
      let y := x • v + ι z
      ‖y‖ ≤ K * size q w f u ∧ y ≠ 0 ∧ Translate u (rep y) ∧
      T t y + (f - w) • B y + t • N y y = 0) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ t f u, |t-l| < η → size q w f u < η →
      Periodic q t f (b t).vel u → |t-l| < δ ∧ |f-w| < δ ∧
      ∃ (x θ : ℝ) (z : Z), 0 ≤ x ∧ x < δ ∧ φ (waveform u) = x * Real.cos θ ∧
      ψ (waveform u) = x * Real.sin θ ∧
      let y := x • v + ι z
      ‖y‖ < δ ∧ y ≠ 0 ∧ Translate u (rep y) ∧
      T t y + (f - w) • B y + t • N y y = 0 := by
  intro δ hδ
  let C := (‖φ‖ + ‖ψ‖) * Real.sqrt 2 + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨min (min r δ) (min (δ / K) (δ / C)),
    lt_min (lt_min hr hδ) (lt_min (div_pos hδ hk) (div_pos hδ hc)), ?_⟩
  intro t f u ht hs hp
  obtain ⟨htr, htδ⟩ := lt_min_iff.mp (lt_min_iff.mp ht).1
  obtain ⟨hsr, hsδ⟩ := lt_min_iff.mp (lt_min_iff.mp hs).1
  obtain ⟨hsK, hsC⟩ := lt_min_iff.mp (lt_min_iff.mp hs).2
  obtain ⟨x, θ, z, hx, hφ, hψ, hy, hrest⟩ := rev t f u htr hsr hp
  have hu : 0 ≤ Ynorm u := by
    unfold Ynorm
    exact add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)
      (Finset.sum_nonneg fun _ _ => add_nonneg lpNorm_nonneg
        (Finset.sum_nonneg fun _ _ => lpNorm_nonneg))
  have hf : |f-w| ≤ size q w f u :=
    le_add_of_nonneg_left (add_nonneg (Xnorm_nonneg q u.mean) hu)
  refine ⟨htδ, hf.trans_lt hsδ, x, θ, z, hx, ?_, hφ, hψ,
    hy.trans_lt ((lt_div_iff₀' hk).mp hsK), hrest⟩
  have hb := phase_bound φ ψ u hp.2.2.1
  rw [phase_rotation _ _ x θ hφ hψ, abs_of_nonneg hx] at hb
  calc
    x ≤ C * Ynorm u :=
      hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hu)
    _ < δ := (lt_div_iff₀' hc).mp ((Ynorm_le_size q w f u).trans_lt hsC)

#print axioms normal_cut

end Karman.Wake
