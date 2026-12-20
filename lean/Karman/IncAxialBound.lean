import Karman.IncSchurReal
import Karman.SchurHalfOne
import Karman.SchurHalfScale
import Karman.SchurSharp
import Karman.SchurLine
import Karman.BinderType

namespace Karman.Wake
open MeasureTheory Set

/-- The physical estimates can be tested on smooth data with arbitrary accuracy.
The form is that of the axial kernel, with both weights included. -/
theorem inc_axial_bound (μ : Measure ℝ) [SigmaFinite μ] (k A c : ℝ)
    (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hz : ∀ᵐ x ∂μ, x ≠ 0)
    (hr : ∀ᵐ x ∂μ, (∫ y, 1 / (Real.sqrt |x-y| * |y| ^ (0.75 : ℝ)) ∂μ) ≤ c / |x| ^ (0.25 : ℝ))
    (tests : ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ,
      Integrable (fun p : ℝ × ℝ => axialK p.1 p.2 * (f p.1)^2 * axialW p.2 / axialW p.1)
        (μ.prod μ) ∧
      Integrable (fun p : ℝ × ℝ => axialK p.1 p.2 * f p.1 * f p.2) (μ.prod μ) ∧
      Integrable (fun t => f t ^ 2) μ ∧ (∫ t, f t ^ 2 ∂μ) ≤ 1 ∧
      A ≤ k * (∫ p : ℝ × ℝ, axialK p.1 p.2 * f p.1 * f p.2 ∂μ.prod μ) + ε) :
    A ≤ k*c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨f,hi,hj,hf,hn,h⟩ := tests ε hε
  refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hk) ε)
  exact (inc_schur_real μ c f hz hi hj hr hf).trans (mul_le_of_le_one_right hc hn)

/-- Positive and two-sided versions needed for the principal field and the correction. -/
theorem inc_axial_half (k A : ℝ) (hk : 0 ≤ k)
    (tests : binder_type% tests in (inc_axial_bound (volume.restrict (Ioi 0)) k A 11)) :
    A ≤ k*11 := by
  have hp : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), 0 < t := ae_restrict_mem measurableSet_Ioi
  refine inc_axial_bound _ k A 11 hk (by norm_num) ?_ ?_ tests
  · exact hp.mono fun t ht => ht.ne'
  · filter_upwards [hp] with t ht
    rw [abs_of_pos ht]
    exact schur_half_scale t ht (schur_half_one schur_sharp)

theorem inc_axial_all (k A : ℝ) (hk : 0 ≤ k)
    (tests : binder_type% tests in (inc_axial_bound volume k A 20)) :
    A ≤ k*20 := by
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by
    simp only [ae_iff, not_not, Set.setOf_eq_eq_singleton, measure_singleton]
  exact inc_axial_bound volume k A 20 hk (by norm_num) hn (hn.mono schur_line) tests

#print axioms inc_axial_bound
#print axioms inc_axial_half
#print axioms inc_axial_all
end Karman.Wake
