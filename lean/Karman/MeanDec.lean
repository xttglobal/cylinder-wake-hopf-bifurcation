import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Real.Basic

namespace Karman.Wake

/-- The mean parametrizations show that `T` maps the kernel of `A` into the
kernel of `B`, and that `M` vanishes on the kernel of `A`. -/
theorem mean_dec {X F U V D C W : Type}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup W] [Module ℝ W]
    (T : X →ₗ[ℝ] F) (A : X →ₗ[ℝ] U) (B : F →ₗ[ℝ] V)
    (L : D →ₗ[ℝ] C) (i : D →ₗ[ℝ] X) (j : C →ₗ[ℝ] F) (M : X →ₗ[ℝ] W)
    (hi : ∀ x, A x = 0 ↔ ∃ d, i d = x) (hj : ∀ f, B f = 0 ↔ ∃ c, j c = f)
    (hd : ∀ d, T (i d) = j (L d)) (hm : ∀ d, M (i d) = 0) :
    (∀ d, A (i d) = 0) ∧ (∀ x, A x = 0 → B (T x) = 0) ∧ (∀ x, A x = 0 → M x = 0) := by
  refine ⟨fun d => (hi (i d)).mpr ⟨d, rfl⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨d, rfl⟩ := (hi x).mp hx
    exact (hj _).mpr ⟨L d, (hd d).symm⟩
  · intro x hx
    obtain ⟨d, rfl⟩ := (hi x).mp hx
    exact hm d

#print axioms mean_dec

end Karman.Wake
