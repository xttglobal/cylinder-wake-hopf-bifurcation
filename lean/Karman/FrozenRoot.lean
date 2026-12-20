import Karman.JetRoot
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! # The selected zero for a complex perturbation of the frozen pencil -/

namespace Karman.Wake

open Filter Metric
open scoped Topology

/-- The fixed point is simple since the derivative of the fixed point map
cannot be one. This uses the full radius allowed by `small_root`. -/
theorem frozen_root {j : ℂ → ℂ} {A : ℂ} (ha : 0.0000167 < ‖A‖)
    (hd : DifferentiableOn ℂ j (closedBall 0 1))
    (hb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖j z - A * z‖ < 0.110 * ‖A‖) :
    ‖selected j‖ < 0.110 ∧ j (selected j) = 0 ∧ deriv j (selected j) ≠ 0 ∧
    ∀ t : ℂ, ‖t‖ < 1 → j t = 0 → selected j = t := by
  have hp : 0 < ‖A‖ := lt_trans (by norm_num) ha
  have hn := norm_pos_iff.mp hp
  let e : ℂ → ℂ := fun z => -(j z - A * z) / A
  have he : DifferentiableOn ℂ e (closedBall 0 1) :=
    (hd.sub (differentiableOn_id.const_mul A)).neg.div_const A
  have hsmall (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : ‖e z‖ < 0.110 := by
    change ‖-(j z - A * z) / A‖ < 0.110
    rw [norm_div, norm_neg]
    exact (div_lt_iff₀ hp).mpr (hb z hz)
  have hz (z : ℂ) : e z = z ↔ j z = 0 := by
    change -(j z - A * z) / A = z ↔ _
    rw [div_eq_iff hn, neg_sub, mul_comm z A, sub_eq_self]
  obtain ⟨⟨x, ⟨hx, hx'⟩, hu⟩, hsimple⟩ := small_root e he hsmall
  have ex : ∃ t ∈ closedBall (0 : ℂ) 1, j t = 0 := ⟨x, hx, (hz x).mp hx'⟩
  have hs : selected j ∈ closedBall (0 : ℂ) 1 ∧ j (selected j) = 0 := by
    rw [selected, dif_pos ex]
    exact ex.choose_spec
  have hfix := (hz _).mpr hs.2
  have ht := hsmall _ hs.1
  rw [hfix] at ht
  refine ⟨ht, hs.2, ?_, ?_⟩
  · have hi : selected j ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]
      exact ht.trans (by norm_num)
    have hj := hd.differentiableAt (closedBall_mem_nhds_of_mem hi)
    have hder : HasDerivAt e (-(deriv j (selected j) - A) / A) (selected j) :=
      (hj.hasDerivAt.sub (hasDerivAt_const_mul A)).neg.div_const A
    intro hzero
    apply hsimple _ hs.1 hfix
    rw [hder.deriv, hzero, zero_sub, neg_neg, div_self hn]
  · intro t h hzero
    have ht' : t ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall, dist_zero_right]; exact h.le
    exact (hu _ ⟨hs.1, hfix⟩).trans (hu t ⟨ht', (hz _).mpr hzero⟩).symm

/-- The local holomorphic implicit branch stays in the unit disc. Uniqueness
in that disc identifies it with the selected zero near the base parameter. -/
theorem frozen_implicit {j : ℂ → ℂ → ℂ} {A : ℂ} {l : ℂ} (ha : 0.0000167 < ‖A‖)
    (h : ∀ᶠ x in 𝓝 l, DifferentiableOn ℂ (j x) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖j x z - A * z‖ < 0.110 * ‖A‖)
    {b : ℂ} (d : (ℂ × ℂ) →L[ℂ] ℂ)
    (hd : HasStrictFDerivAt (Function.uncurry j) d (l, selected (j l)))
    (he : ∀ x, d x = x.1 * b + deriv (j l) (selected (j l)) * x.2) :
    let t := fun x => selected (j x)
    ‖t l‖ < 0.110 ∧ j l (t l) = 0 ∧ HasDerivAt t (-b / deriv (j l) (t l)) l := by
  intro t
  obtain ⟨ht, hz, hn, _⟩ := frozen_root ha h.self_of_nhds.1 h.self_of_nhds.2
  refine ⟨ht, hz, ?_⟩
  let a := deriv (j l) (t l)
  let L := d ∘L ContinuousLinearMap.inr ℂ ℂ ℂ
  have hL (z : ℂ) : L z = a * z := by
    change d (0, z) = _
    simp only [he, zero_mul, zero_add, a, t]
  have hi : L.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := a⁻¹ • ContinuousLinearMap.id ℂ ℂ)
    · apply ContinuousLinearMap.ext
      intro z
      change L (a⁻¹ * z) = z
      rw [hL, mul_inv_cancel_left₀ (show a ≠ 0 from hn)]
    · apply ContinuousLinearMap.ext
      intro z
      change a⁻¹ * L z = z
      rw [hL, inv_mul_cancel_left₀ (show a ≠ 0 from hn)]
  let ψ := hd.implicitFunctionOfProdDomain hi
  have hψ : Tendsto ψ (𝓝 l) (𝓝 (t l)) := hd.tendsto_implicitFunctionOfProdDomain hi
  have ht₁ : ‖t l‖ < 1 := ht.trans (by norm_num)
  have heq : t =ᶠ[𝓝 l] ψ := by
    filter_upwards [h, hψ.norm.eventually_lt_const ht₁,
      hd.eventually_apply_implicitFunctionOfProdDomain hi] with x hx hx₁ hx₂
    exact (frozen_root ha hx.1 hx.2).2.2.2 (ψ x) hx₁ (hx₂.trans hz)
  have hder := (hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.hasDerivAt
  refine (hder.congr_of_eventuallyEq heq).congr_deriv ?_
  change -(L.inverse (d (1, 0))) = -b / a
  rw [neg_div, neg_inj, hi.inverse_apply_eq, hL, mul_div_cancel₀ _ (show a ≠ 0 from hn)]
  simp only [he, one_mul, mul_zero, add_zero]

#print axioms frozen_root
#print axioms frozen_implicit

end Karman.Wake

