import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Real.Basic

namespace Karman.Wake

/-- The sections give surjectivity. Agreement on the section of `A` extends
to the whole space because `T` maps the kernel of `A` into the kernel of `B`. -/
theorem phase_split_onto {X F U V : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (A : X →ₗ[ℝ] U) (B : F →ₗ[ℝ] V)
    (T : X →ₗ[ℝ] F) (Q : U →ₗ[ℝ] V) (i : U →ₗ[ℝ] X) (j : V →ₗ[ℝ] F)
    (hi : ∀ u, A (i u) = u) (hj : ∀ v, B (j v) = v)
    (hm : ∀ x, A x = 0 → B (T x) = 0) (hw : ∀ u, B (T (i u)) = Q u) :
    Function.Surjective A ∧ Function.Surjective B ∧ (∀ x, B (T x) = Q (A x)) := by
  refine ⟨fun u => ⟨i u, hi u⟩, fun v => ⟨j v, hj v⟩, ?_⟩
  intro x
  have h := hm (x - i (A x)) (by rw [map_sub, hi, sub_self])
  rw [map_sub, map_sub, hw, sub_eq_zero] at h
  exact h

#print axioms phase_split_onto

end Karman.Wake
