import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Real.Basic

namespace Karman.Wake

/-- Surjectivity of the mean operator lifts through the parametrizations of the two kernels. -/
theorem mean_block_onto {X F U V D C : Type}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup C] [Module ℝ C]
    (T : X →ₗ[ℝ] F) (A : X →ₗ[ℝ] U) (B : F →ₗ[ℝ] V)
    (i : D →ₗ[ℝ] X) (j : C →ₗ[ℝ] F) (L : D →ₗ[ℝ] C)
    (hcomm : ∀ x, A x = 0 → B (T x) = 0)
    (hi : ∀ d, A (i d) = 0) (hj : ∀ f, B f = 0 → ∃ c, j c = f)
    (hdiag : ∀ d, T (i d) = j (L d)) (h : Function.Surjective L) :
    ∃ S : LinearMap.ker A →ₗ[ℝ] LinearMap.ker B,
      (∀ x, (S x).val = T x.val) ∧ Function.Surjective S := by
  let S : LinearMap.ker A →ₗ[ℝ] LinearMap.ker B :=
    (T.comp A.ker.subtype).codRestrict B.ker (fun x => hcomm x.val x.property)
  refine ⟨S, fun _ => rfl, ?_⟩
  intro f
  obtain ⟨c, hc⟩ := hj f.val f.property
  obtain ⟨d, hd⟩ := h c
  refine ⟨⟨i d, hi d⟩, Subtype.ext ?_⟩
  change T (i d) = f.val
  rw [hdiag, hd, hc]

#print axioms mean_block_onto

end Karman.Wake
