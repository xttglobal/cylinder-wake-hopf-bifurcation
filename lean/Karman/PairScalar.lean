import Karman.CorrectedAt
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace Karman.Wake

open Filter
open scoped Topology

/-- Near a bijective compression, the dual correction does not change the
pairing with the residual of the corrected primal trial. -/
theorem pair_scalar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (u z : E) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      L x - inner ℂ z (L x) • z = y) :
    ∀ᶠ T in 𝓝 L, ∀ U Z : E, inner ℂ (corrected (ContinuousLinearMap.adjoint T) z u Z)
      (T (corrected T u z U)) = inner ℂ Z (T (corrected T u z U)) := by
  let X := (innerSL ℂ u).ker
  let Y := (innerSL ℂ z).ker
  let Q₀ := ContinuousLinearMap.id ℂ E - (innerSL ℂ z).smulRight z
  let Q : E →L[ℂ] Y := Q₀.codRestrict Y (by
    intro v
    change inner ℂ z (v - inner ℂ z v • z) = 0
    simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz])
  let R := fun T : E →L[ℂ] E => Q.comp (T.comp X.subtypeL)
  have hL : Function.Bijective (R L) := by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro y
    obtain ⟨x, ⟨hx, he⟩, huniq⟩ := h y y.property
    refine ⟨⟨x, hx⟩, Subtype.ext he, ?_⟩
    intro v hv
    exact Subtype.ext (huniq v ⟨v.property, congrArg Y.subtypeL hv⟩)
  have hi : (R L).IsInvertible :=
    ⟨_, ContinuousLinearEquiv.coe_ofBijective (R L) (LinearMap.ker_eq_bot.mpr hL.1)
      (LinearMap.range_eq_top.mpr hL.2)⟩
  have ho : IsOpen {S : X →L[ℂ] Y | S.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hc : Continuous R := continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hn : ∀ᶠ T in 𝓝 L, (R T).IsInvertible := hc.continuousAt (ho.mem_nhds hi)
  filter_upwards [hn] with T hT
  have ht : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      T x - inner ℂ z (T x) • z = y := by
    intro y hy
    obtain ⟨x, hx⟩ := hT.surjective ⟨y, hy⟩
    refine ⟨x, ⟨x.property, congrArg Y.subtypeL hx⟩, ?_⟩
    rintro v ⟨hv, he⟩
    have he' : R T ⟨v, hv⟩ = ⟨y, hy⟩ := Subtype.ext he
    exact congrArg X.subtypeL (hT.injective (he'.trans hx.symm))
  intro U Z
  obtain ⟨c, he⟩ := (corrected_at T u z U hz ht).2
  have hq := (corrected_at (ContinuousLinearMap.adjoint T) z u Z hu
    (dual_onto T u z hu hz ht)).1
  symm
  rw [← sub_eq_zero, ← inner_sub_left, he, inner_smul_right, inner_eq_zero_symm.mp hq, mul_zero]

#print axioms pair_scalar

end Karman.Wake
