import Karman.AnalyticFix
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

namespace Karman.Wake

/-- Pairing with a fixed left null vector kills the variation of the correction. -/
theorem local_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (u z U Q : E) (hz : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      L x - inner ℂ z (L x) • z = y)
    (hl : ∀ v, inner ℂ Q (L v) = 0) :
    ∃ D : (E →L[ℂ] E) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun T : E →L[ℂ] E => inner ℂ Q (T (corrected T u z U))) D L ∧
      ∀ M, D M = inner ℂ Q (M (corrected L u z U)) := by
  let c := fun T : E →L[ℂ] E => corrected T u z U
  have hc : AnalyticAt ℂ c L :=
    (analytic_fix L u z U hz h).comp₂ (f := id) (g := fun _ => U) (x := L)
      analyticAt_id analyticAt_const
  have hd := (hasStrictFDerivAt_id L).clm_apply hc.hasStrictFDerivAt
  refine ⟨_, (innerSL ℂ Q).hasStrictFDerivAt.comp L hd, ?_⟩
  intro M
  change inner ℂ Q (L (fderiv ℂ c L M) + M (c L)) = inner ℂ Q (M (c L))
  rw [inner_add_right, hl, zero_add]

#print axioms local_pair

end Karman.Wake
