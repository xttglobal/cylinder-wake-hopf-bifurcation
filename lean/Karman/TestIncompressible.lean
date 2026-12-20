import Karman.Statement

namespace Karman.Wake
open MeasureTheory
open scoped ContDiff

/-- Transfer the derivatives of a scalar test function to the two velocity components. -/
theorem test_incompressible (v : Jet ℝ) (hv : Derivatives v) (φ : Point → ℝ)
    (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hu : tsupport φ ⊆ Ω)
    (hi : ∀ i, Integrable (fun x => φ x * v.d i x i) dx)
    (h : (∫ x, partialD 0 φ x * v.u x 0 ∂dx) + (∫ x, partialD 1 φ x * v.u x 1 ∂dx) = 0) :
    (∫ x, φ x * (v.d 0 x 0 + v.d 1 x 1) ∂dx) = 0 := by
  have hw (i : Idx) : (∫ x, partialD i φ x * v.u x i ∂dx) = -(∫ x, φ x * v.d i x i ∂dx) := by
    simpa only [smul_eq_mul] using (hv.1 i i).2.2 φ hd hs hu
  rw [hw 0, hw 1, ← neg_add, neg_eq_zero] at h
  simp only [mul_add]
  rw [integral_add (hi 0) (hi 1)]
  exact h

#print axioms test_incompressible

end Karman.Wake
