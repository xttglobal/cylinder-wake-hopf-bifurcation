import Karman.SchurTrial
import Karman.StreamPencil

/-! Local solvability for the selected correction, following Karman/OrthoTrial.lean. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- Invertibility of the projected pencil at zero ensures that the correction
chosen by `corrected` satisfies both defining conditions near zero. -/
theorem corrected_near {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L M : E →L[ℂ] E) (u z : E) (U : ℂ → E)
    (hU : AnalyticAt ℂ U 0) (hz : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      L x - inner ℂ z (L x) • z = y) :
    ∀ᶠ t in 𝓝 (0 : ℂ), inner ℂ u (U t - corrected (L + t • M) u z (U t)) = 0 ∧
      ∃ c : ℂ, (L + t • M) (corrected (L + t • M) u z (U t)) = c • z := by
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
  obtain ⟨x, _, he⟩ := schur_trial L M X.subtypeL Q hL U hU
  filter_upwards [he] with t ht
  have ex : ∃ p, inner ℂ u (U t - p) = 0 ∧ ∃ c : ℂ, (L + t • M) p = c • z := by
    refine ⟨U t - (x t : E), ?_, inner ℂ z ((L + t • M) (U t - (x t : E))), ?_⟩
    · rw [sub_sub_cancel]
      exact (x t).property
    · exact sub_eq_zero.mp (congrArg Y.subtypeL ht.1)
  exact (Sector.canon_spec (Sector.exists_best ex)).1

#print axioms corrected_near

end Karman.Wake
