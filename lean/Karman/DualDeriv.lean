import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Differentiability of a dual curve obtained by conjugating its parameter. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- Conjugating the parameter cancels the conjugate-linearity of the inner product
in its first argument. -/
theorem dual_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Z : ℂ → E) (h : DifferentiableAt ℂ Z 0) :
    DifferentiableAt ℂ (fun t => innerSL ℂ (Z (star t))) 0 := by
  have hs : Tendsto star (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    have h0 : Tendsto star (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa only [star_zero] using tendsto_star (0 : ℂ)
    refine tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht using star_ne_zero.mpr ht
  suffices HasDerivAt (fun t => innerSL ℂ (Z (star t))) (innerSL ℂ (deriv Z 0)) 0 from
    this.differentiableAt
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [Function.comp_def, zero_add, star_zero, ContinuousLinearMap.map_smulₛₗ,
    starRingEnd_apply, star_inv₀, star_star, map_sub] using
    ((innerSL ℂ).continuous.tendsto (deriv Z 0)).comp (h.hasDerivAt.tendsto_slope_zero.comp hs)

#print axioms dual_deriv

end Karman.Wake
