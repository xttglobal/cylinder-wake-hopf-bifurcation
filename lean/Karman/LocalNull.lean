import Karman.PairScalar

namespace Karman.Wake

open Filter
open scoped Topology

/-- Near a bijective compression, a zero of the scalar residual gives a
nonzero kernel vector, provided the trial and test pairings are nonzero. -/
theorem local_null {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (u z U Q : E) (hz : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      L x - inner ℂ z (L x) • z = y)
    (hp : inner ℂ u (corrected L u z U) ≠ 0) (hq : inner ℂ Q z ≠ 0) :
    ∀ᶠ T in 𝓝 L, inner ℂ Q (T (corrected T u z U)) = 0 →
      ∃ x : E, x ≠ 0 ∧ T x = 0 := by
  -- As in Karman/PairScalar.lean, invertibility persists on the fixed complements.
  let X := (innerSL ℂ u).ker
  let Y := (innerSL ℂ z).ker
  let Q₀ := ContinuousLinearMap.id ℂ E - (innerSL ℂ z).smulRight z
  let P : E →L[ℂ] Y := Q₀.codRestrict Y (by
    intro v
    change inner ℂ z (v - inner ℂ z v • z) = 0
    simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz])
  let R := fun T : E →L[ℂ] E => P.comp (T.comp X.subtypeL)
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
  intro hs
  have hu := (corrected_at L u z U hz h).1
  obtain ⟨hv, c, he⟩ := corrected_at T u z U hz ht
  rw [inner_sub_right, sub_eq_zero] at hu hv
  refine ⟨corrected T u z U, ?_, ?_⟩
  · intro hzero
    apply hp
    rw [← hu, hv, hzero, inner_zero_right]
  · rw [he, inner_smul_right] at hs
    rw [he, (mul_eq_zero.mp hs).resolve_right hq, zero_smul]

#print axioms local_null

end Karman.Wake
