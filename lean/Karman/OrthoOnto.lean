import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Compact.Basic

namespace Karman.Wake

/-- Replacing the component of `L x` along `z` by the component of `x` along
`u` gives an injective compact perturbation. Its inverse on the complement
of `z` solves the projected equation on the complement of `u`. -/
theorem ortho_onto {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (u z : E) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (hinj : ∀ x, inner ℂ u x = 0 → (∃ c : ℂ, L x = c • z) → x = 0)
    (hindex : ∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (L + K) → Function.Surjective (L + K)) :
    ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧ L x - inner ℂ z (L x) • z = y := by
  let f := innerSL ℂ u - (innerSL ℂ z).comp L
  let K := (ContinuousLinearMap.toSpanSingleton ℂ z).comp f
  have hc : IsCompactOperator K :=
    (isCompactOperator_of_locallyCompactSpace_dom f).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ z)
  have hcoord (x : E) : inner ℂ z ((L + K) x) = inner ℂ u x := by
    change inner ℂ z (L x + (inner ℂ u x - inner ℂ z (L x)) • z) = _
    rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz]
    simp [← add_sub_assoc]
  have hproj (x : E) (hx : inner ℂ u x = 0) :
      (L + K) x = L x - inner ℂ z (L x) • z := by
    change L x + (inner ℂ u x - inner ℂ z (L x)) • z = _
    rw [hx, zero_sub, neg_smul, sub_eq_add_neg]
  have hi : Function.Injective (L + K) := by
    intro x v h
    have hzero : (L + K) (x - v) = 0 := by rw [map_sub, h, sub_self]
    have hx : inner ℂ u (x - v) = 0 := by rw [← hcoord, hzero, inner_zero_right]
    rw [hproj _ hx] at hzero
    exact sub_eq_zero.mp (hinj _ hx ⟨_, sub_eq_zero.mp hzero⟩)
  intro y hy
  obtain ⟨x, hx⟩ := hindex K hc hi y
  have hu₀ : inner ℂ u x = 0 := by rw [← hcoord, hx, hy]
  refine ⟨x, ⟨hu₀, (hproj x hu₀).symm.trans hx⟩, ?_⟩
  rintro v ⟨hv, he⟩
  exact hi ((hproj v hv).trans (he.trans hx.symm))

#print axioms ortho_onto

end Karman.Wake
