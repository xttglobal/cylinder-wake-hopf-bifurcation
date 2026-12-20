import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The stream residual represented by a feature vector -/
noncomputable section
namespace Karman.Wake

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The residual tested on stream velocities, pulled back along the energy embedding. -/
def stressRep (em : E →ₗᵢ[ℂ] F) (rT : ℕ → ℕ → F) (k i : ℕ) : E :=
  ContinuousLinearMap.adjoint em.toContinuousLinearMap (rT k i)

theorem stress_rep (em : E →ₗᵢ[ℂ] F) (rT : ℕ → ℕ → F) (k i : ℕ) (u : E) :
    inner ℂ u (stressRep em rT k i) = inner ℂ (em u) (rT k i) :=
  ContinuousLinearMap.adjoint_inner_right em.toContinuousLinearMap u (rT k i)

#print axioms stress_rep
end Karman.Wake
