import Karman.DualOnto
import Karman.OrthoAnalytic
import Karman.DualDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Karman.Wake

open ContinuousLinearMap (adjoint)
open Filter
open scoped Topology

/-- The corrected adjoint trial gives a differentiable family of tests after
conjugating the parameter. At zero it annihilates the image of the right complement. -/
theorem dual_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L M : E →L[ℂ] E) (u z : E) (Z Q : ℂ → E)
    (hZ : AnalyticAt ℂ Z 0) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      L x - inner ℂ z (L x) • z = y)
    (hq : ∀ᶠ t in 𝓝 (0 : ℂ), inner ℂ z (Z t - Q t) = 0 ∧
      ∃ c : ℂ, (adjoint L + t • adjoint M) (Q t) = c • u) :
    DifferentiableAt ℂ (fun t => innerSL ℂ (Q (star t))) 0 ∧
    (∀ x, inner ℂ u x = 0 → inner ℂ (Q 0) (L x) = 0) ∧
    inner ℂ z (Z 0 - Q 0) = 0 := by
  have hQ := ortho_analytic (adjoint L) (adjoint M) z u Z Q hZ hu
    (dual_onto L u z hu hz h) hq
  obtain ⟨hzq, c, hc⟩ := hq.self_of_nhds
  refine ⟨dual_deriv Q hQ.differentiableAt, ?_, hzq⟩
  intro x hx
  rw [zero_smul, add_zero] at hc
  rw [← L.adjoint_inner_left, hc, inner_smul_left, hx, mul_zero]

#print axioms dual_test

end Karman.Wake
