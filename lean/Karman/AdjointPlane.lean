import Karman.MomentGap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic

namespace Karman.Wake
open scoped InnerProduct

/-- A strict lower bound for the adjoint on the kernel of one functional
excludes a plane on which the primal operator satisfies the opposite bound.
The index condition is used only for a perturbation of rank at most one. -/
theorem adjoint_plane {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) {c : ℝ} (hc : 0 < c)
    (hi : ∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (L† + K) → Function.Surjective (L† + K))
    (hf : ∃ f : E →L[ℂ] ℂ, ∀ y, f y = 0 → y ≠ 0 → c * ‖y‖ < ‖(L†) y‖) :
    ∀ x y : E, (∀ a b : ℂ, ‖L (a • x + b • y)‖ ≤ c * ‖a • x + b • y‖) →
      ¬ LinearIndependent ℂ ![x, y] := by
  obtain ⟨f, hf⟩ := hf
  intro x y hplane hli
  have hind : y ≠ 0 ∧ ∀ a : ℂ, a • y ≠ x := linearIndependent_fin2.mp hli
  -- The image of ker f under the adjoint intersects the plane trivially.
  have hker (w : E) (hw : f w = 0) (a b : ℂ) (he : (L†) w = a • x + b • y) :
      w = 0 := by
    by_contra hn
    have hg := hf w hw hn
    have hp : 0 < ‖(L†) w‖ := (mul_pos hc (norm_pos_iff.mpr hn)).trans hg
    have hb := hplane a b
    rw [← he] at hb
    have hcs := re_inner_le_norm (𝕜 := ℂ) w (L ((L†) w))
    rw [← L.adjoint_inner_left, inner_self_eq_norm_mul_norm] at hcs
    apply (mul_lt_mul_of_pos_right hg hp).not_ge
    refine hcs.trans ?_
    rw [mul_comm c, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg w)
  obtain ⟨u, hu⟩ : ∃ u : E, ∀ z : E, f (z - f z • u) = 0 := by
    by_cases h : ∀ z, f z = 0
    · exact ⟨0, fun _ => h _⟩
    obtain ⟨v, hv⟩ := not_forall.mp h
    refine ⟨(f v)⁻¹ • v, fun z => ?_⟩
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hv,
      mul_one, sub_self]
  -- Replace the image of the complementary direction by y.
  let K := (ContinuousLinearMap.toSpanSingleton ℂ (y - (L†) u)).comp f
  have hcompact : IsCompactOperator K :=
    (isCompactOperator_of_locallyCompactSpace_dom f).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (y - (L†) u))
  have hrep (z : E) : (L† + K) z = (L†) (z - f z • u) + f z • y := by
    change (L†) z + f z • (y - (L†) u) = _
    rw [smul_sub, map_sub, map_smul, sub_add_eq_add_sub, add_sub_assoc]
  have hpre (z : E) (a : ℂ) (hz : (L† + K) z = a • x) :
      z - f z • u = 0 ∧ f z • y = a • x := by
    rw [hrep] at hz
    have hw := hker _ (hu z) a (-f z) (by rw [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq]; exact hz)
    rw [hw, map_zero, zero_add] at hz
    exact ⟨hw, hz⟩
  have hinj : Function.Injective (L† + K) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨hw, he⟩ := hpre z 0 (by rw [hz, zero_smul])
    rw [zero_smul] at he
    rw [(smul_eq_zero.mp he).resolve_right hind.1, zero_smul, sub_zero] at hw
    exact hw
  obtain ⟨z, hz⟩ := hi K hcompact hinj x
  have he := (hpre z 1 (by rw [hz, one_smul])).2
  rw [one_smul] at he
  exact hind.2 _ he

#print axioms adjoint_plane

end Karman.Wake
