import Karman.KernelLift
import Karman.QuotientLift
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace Karman.Wake

/-- Transport finite-dimensionality of the cokernel and equality of kernel and
cokernel dimensions through the commuting square. -/
theorem phase_index_lift {X Y U V : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (T : X →ₗ[ℝ] Y) (Q : U →ₗ[ℝ] V) (A : X →ₗ[ℝ] U) (B : Y →ₗ[ℝ] V)
    (ha : Function.Surjective A) (hb : Function.Surjective B)
    (comm : ∀ x, B (T x) = Q (A x))
    (onto : ∀ y, B y = 0 → ∃ x, A x = 0 ∧ T x = y)
    (inj : ∀ x, T x = 0 → A x = 0 → x = 0)
    (fin : FiniteDimensional ℝ (V ⧸ LinearMap.range Q))
    (eq : Module.finrank ℝ (V ⧸ LinearMap.range Q) = Module.finrank ℝ (LinearMap.ker Q)) :
    FiniteDimensional ℝ (Y ⧸ LinearMap.range T) ∧
    Module.finrank ℝ (Y ⧸ LinearMap.range T) = Module.finrank ℝ (LinearMap.ker T) := by
  obtain ⟨e⟩ := quotient_lift T Q A B ha hb comm onto
  obtain ⟨k⟩ := kernel_lift T Q A B ha comm onto inj
  exact ⟨e.symm.finiteDimensional, e.finrank_eq.trans (eq.trans k.finrank_eq.symm)⟩

#print axioms phase_index_lift

end Karman.Wake
