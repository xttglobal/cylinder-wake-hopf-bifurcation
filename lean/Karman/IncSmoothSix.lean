import Karman.IncAxialTrace
import Karman.IncSliceEnergy
import Mathlib.Analysis.Real.Sqrt

namespace Karman.Wake
open Filter MeasureTheory
open scoped Topology

/-- Two applications of the fundamental theorem of calculus, first along the
axis and then across each slice. Smooth tests suffice in duality. -/
theorem inc_smooth_six (b z u : ℝ)
    (slices : ∃ (d e h : ℝ → ℝ) (g w : ℝ → ℝ → ℝ),
      (∀ t, HasDerivAt (fun x => (d x)^2) (h t) t) ∧ Integrable h ∧
      Tendsto (fun t => d t ^ 2) atBot (𝓝 0) ∧ Tendsto (fun t => d t ^ 2) atTop (𝓝 0) ∧
      (∫ t, |h t|) ≤ 2*b*z ∧
      (∀ᵐ t ∂volume, Integrable (fun y => g t y ^ 2) ∧ (∫ y, g t y ^ 2) ≤ d t ^ 2 ∧
        (∀ y, HasDerivAt (fun x => g t x ^ 2) (w t y) y) ∧ Integrable (w t) ∧
        Tendsto (fun y => g t y ^ 2) atBot (𝓝 0) ∧ Tendsto (fun y => g t y ^ 2) atTop (𝓝 0) ∧
        (∫ y, |w t y|) ≤ 2*d t*e t) ∧
      Integrable (fun t => ∫ y, g t y ^ 6) ∧ Integrable (fun t => e t ^ 2) ∧
      (∫ t, e t ^ 2) ≤ z^2 ∧ u^6 ≤ ∫ t, ∫ y, g t y ^ 6) :
    ∃ D : ℝ, D^2 ≤ b*z ∧ u^6 ≤ D^4*z^2 := by
  obtain ⟨d,e,h,g,w,hh,hi,hm,hp,hg,hs,hf,hj,hz,hu⟩ := slices
  have bound := inc_axial_trace _ h b z hh hi hm hp hg
  have hD := Real.sq_sqrt ((sq_nonneg (d 0)).trans (bound 0))
  refine ⟨_,hD.le,inc_slice_energy d e _ _ z u ?_ ?_ hf hj hz hu⟩
  · exact ae_of_all _ fun t => (bound t).trans hD.ge
  · filter_upwards [hs] with t ht
    obtain ⟨hi,hd,hw,hw',hm,hp,hh⟩ := ht
    apply inc_slice_six _ _ _ _ hi hd
    exact ae_of_all _ (inc_axial_trace _ (w t) (d t) (e t) hw hw' hm hp hh)

#print axioms inc_smooth_six
end Karman.Wake
