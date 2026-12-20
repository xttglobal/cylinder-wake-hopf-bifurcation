import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Real.Basic

namespace Karman.Wake

/-- In a commuting square, if `A` is surjective and `T` maps `ker A` bijectively
onto `ker B`, then `A` induces an equivalence between `ker T` and `ker Q`. -/
theorem kernel_lift {X Y U V : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (T : X →ₗ[ℝ] Y) (Q : U →ₗ[ℝ] V) (A : X →ₗ[ℝ] U) (B : Y →ₗ[ℝ] V)
    (ha : Function.Surjective A)
    (comm : ∀ x, B (T x) = Q (A x))
    (onto : ∀ y, B y = 0 → ∃ x, A x = 0 ∧ T x = y)
    (inj : ∀ x, T x = 0 → A x = 0 → x = 0) :
    Nonempty ((LinearMap.ker T) ≃ₗ[ℝ] (LinearMap.ker Q)) := by
  let f : LinearMap.ker T →ₗ[ℝ] LinearMap.ker Q :=
    LinearMap.codRestrict _ (A.domRestrict (LinearMap.ker T)) (by
      intro x
      change Q (A x) = 0
      rw [← comm, T.map_coe_ker, map_zero])
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro x y hxy
    have heq : A x = A y := congrArg (fun u : LinearMap.ker Q => (u : U)) hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply inj
    · rw [map_sub, T.map_coe_ker, T.map_coe_ker, sub_self]
    · rw [map_sub, heq, sub_self]
  · intro u
    obtain ⟨x, hx⟩ := ha u
    have hB : B (T x) = 0 := by rw [comm, hx, Q.map_coe_ker]
    obtain ⟨z, hz, hT⟩ := onto (T x) hB
    have hk : x - z ∈ LinearMap.ker T := by rw [LinearMap.mem_ker, map_sub, hT, sub_self]
    refine ⟨⟨x - z, hk⟩, Subtype.ext ?_⟩
    change A (x - z) = (u : U)
    rw [map_sub, hz, sub_zero, hx]

#print axioms kernel_lift

end Karman.Wake
