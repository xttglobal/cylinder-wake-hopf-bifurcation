import Karman.AmplitudeCut
import Karman.PhaseNorm
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Recover the physical wave along a branch of normalized profiles. -/

namespace Karman.Wake
open Filter
open scoped Topology

/-- The slope of the physical wave at zero is the limiting normalized velocity.
The norm estimate on representatives also controls the full perturbation size. -/
theorem normal_wave {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace) (Q : ℝ → X) (q w : ℝ) (W : ℝ → ℝ)
    (hQ : ContinuousAt Q 0) (hW : ContinuousAt W 0) (hw : W 0 = w)
    (hrep : ∀ y, Y (rep y) ∧ waveform (rep y) = M y)
    (C : ℝ) (hc : ∀ y, Xnorm q (rep y).mean + Ynorm (rep y) ≤ C * ‖y‖) :
    let P := fun x : ℝ => rep (x • Q x)
    (∀ᶠ x in 𝓝 (0 : ℝ), Y (P x)) ∧ waveform (P 0) = 0 ∧
      HasDerivAt (waveform ∘ P) (M (Q 0)) 0 ∧
      Tendsto (fun x => size q w (W x) (P x)) (𝓝[>] 0) (𝓝 0) := by
  intro P
  have hY (x : ℝ) : Y (P x) := (hrep (x • Q x)).1
  have hP (x : ℝ) : waveform (P x) = x • M (Q x) :=
    (hrep (x • Q x)).2.trans (map_smul M x (Q x))
  have hz : waveform (P 0) = 0 := (hP 0).trans (zero_smul ℝ _)
  refine ⟨Eventually.of_forall hY, hz, ?_, ?_⟩
  · apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have ht := (M.continuous.continuousAt.comp' hQ).tendsto
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Function.comp_apply, Function.comp_apply, zero_add, hz, sub_zero, hP,
      inv_smul_smul₀ (show x ≠ 0 from hx)]
  · have hb : ContinuousAt (fun x : ℝ => C * ‖x • Q x‖ + |W x - w|) 0 :=
      ((continuousAt_id.smul hQ).norm.const_mul C).add (hW.sub continuousAt_const).abs
    have ht : Tendsto (fun x : ℝ => C * ‖x • Q x‖ + |W x - w|) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul, norm_zero, mul_zero, hw, sub_self, abs_zero, add_zero] using hb.tendsto
    refine tendsto_const_nhds.squeeze (ht.mono_left nhdsWithin_le_nhds) ?_ ?_
    · intro x
      have hy : 0 ≤ Ynorm (P x) := nonneg_of_mul_nonneg_right
        ((norm_nonneg _).trans (waveform_bound _ (hY x))) (Real.sqrt_pos.2 (by norm_num))
      exact add_nonneg (add_nonneg (Xnorm_nonneg q _) hy) (abs_nonneg _)
    · intro x
      exact add_le_add (hc (x • Q x)) le_rfl

#print axioms normal_wave

end Karman.Wake
