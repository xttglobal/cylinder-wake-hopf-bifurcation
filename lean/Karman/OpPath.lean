import Karman.StreamPencil
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

namespace Karman.Wake

/-- When the mass operator is constant, the joint differential of the pencil
splits into the derivative of the operator path and the spectral increment.
The path parameter may be real or complex. -/
theorem op_path {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace 𝕜 E] [IsScalarTower 𝕜 ℂ E]
    (A : 𝕜 → StreamPencil E) (l : 𝕜) (t : ℂ)
    (h : ContDiffAt 𝕜 1 (fun s => (A s).L) l)
    (hM : ∀ s, (A s).M = (A l).M) :
    ∃ d : (𝕜 × ℂ) →L[𝕜] (E →L[ℂ] E),
      HasStrictFDerivAt (fun x : 𝕜 × ℂ => (A x.1).op x.2) d (l, t) ∧
      ∀ x, d x = x.1 • deriv (fun s => (A s).L) l + x.2 • (A l).M := by
  have hL := (h.hasStrictDerivAt one_ne_zero).hasStrictFDerivAt.comp (l, t)
    (ContinuousLinearMap.fst 𝕜 𝕜 ℂ).hasStrictFDerivAt
  let B := (ContinuousLinearMap.toSpanSingleton ℂ (A l).M).restrictScalars 𝕜
  have hB := B.hasStrictFDerivAt.comp (l, t)
    (ContinuousLinearMap.snd 𝕜 𝕜 ℂ).hasStrictFDerivAt
  have hop : (fun x : 𝕜 × ℂ => (A x.1).op x.2) =
      fun x => (A x.1).L + x.2 • (A l).M := by
    funext x
    rw [StreamPencil.op, hM x.1]
  rw [hop]
  exact ⟨_, hL.add hB, fun _ => rfl⟩

#print axioms op_path

end Karman.Wake
