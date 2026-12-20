import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

namespace Karman.Wake

/-- A bijective mean operator has trivial kernel and cokernel, hence index zero. -/
theorem mean_coker {X F : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup F] [Module ℝ F]
    (S : X →ₗ[ℝ] F) (hinj : Function.Injective S) (hs : Function.Surjective S) :
    FiniteDimensional ℝ (F ⧸ LinearMap.range S) ∧
    Module.finrank ℝ (F ⧸ LinearMap.range S) = Module.finrank ℝ (LinearMap.ker S) := by
  haveI : Subsingleton (F ⧸ LinearMap.range S) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hs)
  haveI : Subsingleton (LinearMap.ker S) :=
    Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨inferInstance, (Module.finrank_eq_zero_of_subsingleton ℝ _).trans
    (Module.finrank_eq_zero_of_subsingleton ℝ _).symm⟩

#print axioms mean_coker

end Karman.Wake
