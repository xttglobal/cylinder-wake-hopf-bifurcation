import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Solvability of the phase equation from the dimension of the cokernel. -/

namespace Karman.Wake

/-- The phase projection identifies the two-dimensional real cokernel with ℂ.
The splitting then supplies a solution in the chosen phase coordinates. -/
theorem phase_index {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Y) (P : Y →L[ℝ] ℂ) (ι : Z →L[ℝ] X)
    (hP : Function.Surjective P) (hL : ∀ x, P (L x) = 0)
    [FiniteDimensional ℝ (Y ⧸ LinearMap.range L.toLinearMap)]
    (hi : Module.finrank ℝ (Y ⧸ LinearMap.range L.toLinearMap) = 2)
    (hsplit : ∀ x, ∃ z : Z, L (ι z) = L x) :
    ∀ y, P y = 0 → ∃ z, L (ι z) = y := by
  have hker : LinearMap.range L.toLinearMap ≤ LinearMap.ker P.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact hL x
  let Q := (LinearMap.range L.toLinearMap).liftQ P.toLinearMap hker
  have hsur : Function.Surjective Q := by
    intro c
    obtain ⟨y, hy⟩ := hP c
    exact ⟨Submodule.Quotient.mk y, hy⟩
  have hinj : Function.Injective Q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hi.trans Complex.finrank_real_complex.symm)).mpr hsur
  intro y hy
  have hmem : y ∈ LinearMap.range L.toLinearMap := by
    rw [← Submodule.Quotient.mk_eq_zero]
    apply hinj
    rw [map_zero]
    exact hy
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hmem
  obtain ⟨z, hz⟩ := hsplit x
  exact ⟨z, hz.trans hx⟩

#print axioms phase_index

end Karman.Wake
