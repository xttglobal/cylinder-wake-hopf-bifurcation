import Karman.SchurAnalytic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Analyticity of orthogonally corrected trials, following Karman/OrthoTrial.lean. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- The projected equation determines the given trial locally, so analytic
dependence of the uncorrected trial passes to the corrected trial. -/
theorem ortho_analytic {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L M : E →L[ℂ] E) (u z : E) (U P : ℂ → E)
    (hU : AnalyticAt ℂ U 0) (hz : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      L x - inner ℂ z (L x) • z = y)
    (hp : ∀ᶠ t in 𝓝 (0 : ℂ), inner ℂ u (U t - P t) = 0 ∧
      ∃ c : ℂ, (L + t • M) (P t) = c • z) :
    AnalyticAt ℂ P 0 := by
  classical
  let X := (innerSL ℂ u).ker
  let Y := (innerSL ℂ z).ker
  let Q₀ := ContinuousLinearMap.id ℂ E - (innerSL ℂ z).smulRight z
  let Q : E →L[ℂ] Y := Q₀.codRestrict Y (by
    intro v
    change inner ℂ z (v - inner ℂ z v • z) = 0
    simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz])
  have hL : Function.Bijective (Q.comp (L.comp X.subtypeL)) := by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro y
    obtain ⟨x, ⟨hx, he⟩, huniq⟩ := h y y.property
    refine ⟨⟨x, hx⟩, Subtype.ext he, ?_⟩
    intro v hv
    exact Subtype.ext (huniq v ⟨v.property, congrArg Y.subtypeL hv⟩)
  let x : ℂ → X := fun t =>
    if ht : inner ℂ u (U t - P t) = 0 then ⟨U t - P t, ht⟩ else 0
  have he : (fun t => U t - X.subtypeL (x t)) =ᶠ[𝓝 0] P := by
    filter_upwards [hp] with t ht
    dsimp only [x]
    rw [dif_pos ht.1]
    exact sub_sub_cancel _ _
  refine (schur_analytic L M X.subtypeL Q hL U hU x ?_).congr he
  filter_upwards [he, hp] with t het ht
  obtain ⟨c, hc⟩ := ht.2
  change U t - X.subtypeL (x t) = P t at het
  rw [het, hc]
  apply Subtype.ext
  change c • z - inner ℂ z (c • z) • z = (0 : E)
  simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hz]

#print axioms ortho_analytic

end Karman.Wake
