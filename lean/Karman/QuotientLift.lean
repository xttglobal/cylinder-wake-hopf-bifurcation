import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Equiv

namespace Karman.Wake

/-- A commuting square with surjective vertical maps induces an isomorphism
of cokernels when the top map carries the first kernel onto the second. -/
theorem quotient_lift {X Y U V : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (T : X →ₗ[ℝ] Y) (Q : U →ₗ[ℝ] V) (A : X →ₗ[ℝ] U) (B : Y →ₗ[ℝ] V)
    (ha : Function.Surjective A) (hb : Function.Surjective B)
    (comm : ∀ x, B (T x) = Q (A x))
    (onto : ∀ y, B y = 0 → ∃ x, A x = 0 ∧ T x = y) :
    Nonempty ((Y ⧸ LinearMap.range T) ≃ₗ[ℝ] (V ⧸ LinearMap.range Q)) := by
  have h : (LinearMap.range Q).comap B = LinearMap.range T := by
    apply le_antisymm
    · intro y hy
      change B y ∈ LinearMap.range Q at hy
      obtain ⟨u, hu⟩ := hy
      obtain ⟨x, rfl⟩ := ha u
      have hz : B (y - T x) = 0 := by rw [map_sub, comm, hu, sub_self]
      obtain ⟨z, _, htz⟩ := onto _ hz
      exact ⟨z + x, by rw [map_add, htz, sub_add_cancel]⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨A x, (comm x).symm⟩
  refine ⟨LinearEquiv.ofBijective ((LinearMap.range T).mapQ (LinearMap.range Q) B h.ge)
    ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, h, Submodule.mkQ_map_self]
  · intro v
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨y, rfl⟩ := hb v
    exact ⟨Submodule.Quotient.mk y, rfl⟩

#print axioms quotient_lift

end Karman.Wake
