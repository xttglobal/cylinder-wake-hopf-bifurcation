import Karman.Statement
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The closed-range and index-zero argument for the steady linearization. -/

namespace Karman.Wake

open MeasureTheory

/-- Solvability on a dense set makes the closed range all of the target.
Index zero then forces every homogeneous steady solution to vanish. -/
theorem h1_dense {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (S : Set F) (hs : Dense S)
    (hclosed : IsClosed (Set.range T)) (hi : Module.finrank ℝ (LinearMap.ker T.toLinearMap) =
      Module.finrank ℝ (F ⧸ LinearMap.range T.toLinearMap))
    [FiniteDimensional ℝ (LinearMap.ker T.toLinearMap)]
    {l q : ℝ} {u : Jet ℝ} (hsolve : ∀ f ∈ S, ∃ x, T x = f)
    (hgraph : ∀ v, X₀ q v → ∀ p : Pressure ℝ, D1 q p → lin l u v =ᵐ[dx] p.grad →
      ∃ x, T x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0)) : H1 q l u := by
  have hsurj : Function.Surjective T :=
    hs.induction (P := fun f => f ∈ Set.range T) hsolve hclosed
  haveI : Subsingleton (F ⧸ LinearMap.range T.toLinearMap) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hsurj)
  have hker : LinearMap.ker T.toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp (hi.trans Module.finrank_zero_of_subsingleton)
  intro v hv p hp heq
  obtain ⟨x, hx, hzero⟩ := hgraph v hv p hp heq
  exact hzero (LinearMap.ker_eq_bot.mp hker (hx.trans (map_zero T).symm))

#print axioms h1_dense

end Karman.Wake
