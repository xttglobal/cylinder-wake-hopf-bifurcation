import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach

namespace Karman.Wake

open ContinuousLinearMap (adjoint)

/-- Bijectivity of the compression from `uᗮ` to `zᗮ` passes to the reverse
compression of the adjoint. The inverse is the adjoint of the original inverse. -/
theorem dual_onto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (u z : E) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧ L x - inner ℂ z (L x) • z = y) :
    ∀ y, inner ℂ u y = 0 → ∃! x, inner ℂ z x = 0 ∧
      adjoint L x - inner ℂ u (adjoint L x) • u = y := by
  let X := (innerSL ℂ u).ker
  let Y := (innerSL ℂ z).ker
  let Q₀ := ContinuousLinearMap.id ℂ E - (innerSL ℂ z).smulRight z
  let Q : E →L[ℂ] Y := Q₀.codRestrict Y (by
    intro v
    change inner ℂ z (v - inner ℂ z v • z) = 0
    simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz])
  let R := Q.comp (L.comp X.subtypeL)
  have hR : Function.Bijective R := by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro y
    obtain ⟨x, ⟨hx, he⟩, huniq⟩ := h y y.property
    refine ⟨⟨x, hx⟩, Subtype.ext he, ?_⟩
    intro v hv
    exact Subtype.ext (huniq v ⟨v.property, congrArg Y.subtypeL hv⟩)
  let e := ContinuousLinearEquiv.ofBijective R (LinearMap.ker_eq_bot.mpr hR.1)
    (LinearMap.range_eq_top.mpr hR.2)
  let S (x : Y) : X := ⟨adjoint L x - inner ℂ u (adjoint L x) • u, by
    change inner ℂ u (adjoint L x - inner ℂ u (adjoint L x) • u) = 0
    simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]⟩
  have pair (x : Y) (v : X) : inner ℂ (S x) v = inner ℂ x (e v) := by
    have hx : inner ℂ z (x : E) = 0 := x.property
    have hv : inner ℂ u (v : E) = 0 := v.property
    change inner ℂ (adjoint L x - inner ℂ u (adjoint L x) • u) (v : E) =
      inner ℂ (x : E) (L v - inner ℂ z (L v) • z)
    rw [inner_sub_left, inner_smul_left, hv, mul_zero, sub_zero, L.adjoint_inner_left,
      inner_sub_right, inner_smul_right, inner_eq_zero_symm.mp hx, mul_zero, sub_zero]
  intro y hy
  let b : X := ⟨y, hy⟩
  let a := adjoint e.symm.toContinuousLinearMap b
  have inv (w : Y) : inner ℂ a w = inner ℂ b (e.symm w) :=
    e.symm.toContinuousLinearMap.adjoint_inner_left w b
  have ha : S a = b := by
    apply ext_inner_right ℂ
    intro v
    rw [pair, inv, e.symm_apply_apply]
  refine ⟨a, ⟨a.property, congrArg X.subtypeL ha⟩, ?_⟩
  rintro x ⟨hx, he⟩
  let c : Y := ⟨x, hx⟩
  have hc : S c = b := Subtype.ext he
  suffices c = a from congrArg Y.subtypeL this
  apply ext_inner_right ℂ
  intro w
  rw [inv, ← hc, pair, e.apply_symm_apply]

#print axioms dual_onto

end Karman.Wake
