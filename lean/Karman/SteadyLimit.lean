import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Passage to the limit in the quadratic steady equation. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- Every sequential limit of nearby steady states solves the equation at the limiting
parameter, even when continuity of the selected branch is still unknown. -/
theorem steady_limit {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L M : E →L[ℝ] F) (N : E →L[ℝ] E →L[ℝ] F) (c d : F) (a : ℝ → E) (l : ℝ)
    (h : ∀ᶠ s in 𝓝 l, c + L (a s) + s • (d + M (a s) + N (a s) (a s)) = 0)
    (u : ℕ → ℝ) (x : E) (hu : Tendsto u atTop (𝓝 l))
    (hx : Tendsto (fun n => a (u n)) atTop (𝓝 x)) :
    c + L x + l • (d + M x + N x x) = 0 := by
  have hL := (tendsto_const_nhds (x := c)).add ((L.continuous.tendsto x).comp hx)
  have hM := (tendsto_const_nhds (x := d)).add ((M.continuous.tendsto x).comp hx)
  have hN := (N.continuous₂.tendsto (x, x)).comp (hx.prodMk_nhds hx)
  exact tendsto_nhds_unique_of_eventuallyEq (hL.add (hu.smul (hM.add hN)))
    tendsto_const_nhds (hu.eventually h)

#print axioms steady_limit

end Karman.Wake
