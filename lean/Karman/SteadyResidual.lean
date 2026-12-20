import Karman.SteadyIFT
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Analyticity of a continuous solution branch for the quadratic steady residual. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- Bijectivity of the linearized steady residual gives analyticity of the given branch. -/
theorem steady_residual {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (c d : Y) (L M : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y)
    (l : ℝ) (a : ℝ → X) (ha : ContinuousAt a l)
    (hsol : ∀ᶠ t in 𝓝 l, c + L (a t) + t • (d + M (a t) + N (a t) (a t)) = 0)
    (T : X →L[ℝ] Y) (hT : ∀ x, T x = L x + l • (M x + N x (a l) + N (a l) x))
    (hb : Function.Bijective T) : AnalyticAt ℝ a l := by
  let R := fun (t : ℝ) (x : X) => c + L x + t • (d + M x + N x x)
  have hd : HasFDerivAt (R l) T (a l) := by
    have hN := N.hasFDerivAt.clm_apply (hasFDerivAt_id (a l))
    have hM := ((M.hasFDerivAt.const_add d).add hN).const_smul l
    apply ((L.hasFDerivAt.const_add c).add hM).congr_fderiv
    apply ContinuousLinearMap.ext
    intro x
    change L x + l • (M x + (N (a l) x + N x (a l))) = T x
    rw [hT, add_assoc (M x), add_comm (N x (a l))]
  obtain ⟨A, hA, _, heq⟩ := steady_ift Set.univ l (Set.mem_univ l) a ha.continuousWithinAt
    R (steady_poly c d L M N l (a l)) (hsol.filter_mono nhdsWithin_le_nhds) T hd hb
  rw [nhdsWithin_univ] at heq
  exact hA.congr (heq.mono fun _ h => h.symm)

#print axioms steady_residual

end Karman.Wake
