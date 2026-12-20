import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-! An inverse estimate for the normalized waveform operator. -/

namespace Karman.Wake

/-- The normalized operator maps bijectively onto the closed kernel of the
first Fourier projection, so its inverse is bounded on that kernel. -/
theorem normal_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ℝ → X →L[ℝ] Y) (l : ℝ) (π : Y →L[ℝ] ℂ)
    (hπ : ∀ x, π (T l x) = 0)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (ι : Z →L[ℝ] X) (hinj : Function.Injective ((T l).comp ι))
    (hsur : ∀ y, π y = 0 → ∃ z, T l (ι z) = y) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Z, ‖z‖ ≤ C * ‖T l (ι z)‖ := by
  let A := (T l).comp ι
  have hr : Set.range A = {y | π y = 0} := by
    ext y
    exact ⟨by rintro ⟨z, rfl⟩; exact hπ (ι z), hsur y⟩
  have hc : IsClosed (Set.range A) := hr.symm ▸ isClosed_eq π.continuous continuous_const
  let e := A.equivRange hinj hc
  obtain ⟨C, hC, hb⟩ := e.symm.toContinuousLinearMap.bound
  refine ⟨C, hC, fun z => ?_⟩
  have h : ‖e.symm (e z)‖ ≤ C * ‖e z‖ := hb (e z)
  rw [e.symm_apply_apply] at h
  exact h

#print axioms normal_bound

end Karman.Wake
