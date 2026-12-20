import Karman.PhaseAction

namespace Karman.Wake
open MeasureTheory Set
open scoped Real

/-- Translating time preserves an almost everywhere periodic assertion on one period. -/
theorem osc_shift (f : ℝ → Prop) (hf : Function.Periodic f (2 * Real.pi))
    (h : ∀ᵐ t ∂dτ, f t) (t : ℝ) : ∀ᵐ s ∂dτ, f (s + t) := by
  rw [dτ] at h ⊢
  have h₀ : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc 0 (2 * π) → f s :=
    ae_imp_of_ae_restrict h
  have hall : ∀ᵐ s ∂(volume : Measure ℝ), ∀ n : ℤ,
      s + (t - n • (2 * π)) ∈ Icc 0 (2 * π) → f (s + (t - n • (2 * π))) := by
    refine ae_all_iff.mpr fun n => ?_
    exact (measurePreserving_add_right (volume : Measure ℝ)
      (t - n • (2 * π))).quasiMeasurePreserving.ae h₀
  apply ae_restrict_of_ae
  filter_upwards [hall] with s hs
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2 * π by positivity) (s + t) 0
  rw [zero_add] at hn
  specialize hs n
  rw [← add_sub_assoc, hf.sub_zsmul_eq] at hs
  exact hs ⟨hn.1, hn.2.le⟩

#print axioms osc_shift

end Karman.Wake
