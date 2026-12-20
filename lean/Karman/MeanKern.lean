import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Real.Basic

namespace Karman.Wake

/-- If `M` kills the kernel of `A` and detects zero on the image of a section,
then every vector killed by `M` has zero `A`-coordinate. -/
theorem mean_kern {X U W : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (A : X →ₗ[ℝ] U) (k : U →ₗ[ℝ] X) (M : X →ₗ[ℝ] W)
    (hk : ∀ u, A (k u) = u) (hm : ∀ x, A x = 0 → M x = 0)
    (hz : ∀ u, M (k u) = 0 → k u = 0) :
    ∀ x, M x = 0 → A x = 0 := by
  intro x hx
  have h := hm (k (A x) - x) (by rw [map_sub, hk, sub_self])
  rw [map_sub, hx, sub_zero] at h
  exact (hk (A x)).symm.trans ((congrArg A (hz (A x) h)).trans (map_zero A))

#print axioms mean_kern

end Karman.Wake
