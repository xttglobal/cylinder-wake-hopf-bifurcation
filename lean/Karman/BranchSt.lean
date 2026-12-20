import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

/-! Local inversion with simultaneous monotonicity of frequency and Strouhal number.
Adapted from Karman/BranchInverse.lean and Karman/Observable.lean. -/

open Filter
open scoped Topology

namespace Karman.Wake

private theorem strictMonoOn_around_st {f : ℝ → ℝ} {x t : ℝ}
    (hf : AnalyticAt ℝ f x) (df : HasDerivAt f t x) (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ StrictMonoOn f (Set.Icc (x - d) (x + d)) := by
  have hd : 0 < deriv f x := df.deriv.symm ▸ ht
  have he : {y | 0 < deriv f y} ∈ 𝓝 x :=
    hf.deriv.continuousAt.tendsto.eventually_const_lt hd
  obtain ⟨d, hd, hsub⟩ := (nhds_basis_Icc_pos x).mem_iff.mp he
  have hp : ∀ y ∈ Set.Icc (x - d) (x + d), 0 < deriv f y := fun _ hy => hsub hy
  refine ⟨d, hd, strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_⟩
  · exact fun y hy =>
      (differentiableAt_of_deriv_ne_zero (hp y hy).ne').continuousAt.continuousWithinAt
  · exact fun y hy => hp y (interior_subset hy)

/-- Invert the length parameter near zero squared amplitude. Frequency and Strouhal
number increase on a common right interval. -/
theorem branch_st {L W E : ℝ → ℝ} {a b c : ℝ}
    (hL : AnalyticAt ℝ L 0) (hW : AnalyticAt ℝ W 0)
    (dL : HasDerivAt L a 0) (dW : HasDerivAt W b 0) (dE : HasDerivAt E c 0)
    (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < L 0) (hs : 0 < (b/a - W 0/L 0)/(2*Real.pi*L 0)) :
    ∃ S : ℝ → ℝ, S (L 0) = 0 ∧ ContinuousAt S (L 0) ∧
      (∀ᶠ s in 𝓝 (0:ℝ), S (L s) = s) ∧ (∀ᶠ l in 𝓝 (L 0), L (S l) = l) ∧
      (∀ᶠ l in 𝓝 (L 0), 0 < S l ↔ L 0 < l) ∧
      HasDerivAt (W ∘ S) (b/a) (L 0) ∧ HasDerivAt (E ∘ S) (c/a) (L 0) ∧
      ∃ d : ℝ, 0 < d ∧ StrictMonoOn (W ∘ S) (Set.Icc (L 0) (L 0 + d)) ∧
        StrictMonoOn (fun t => (W ∘ S) t / (Real.pi*t)) (Set.Icc (L 0) (L 0 + d)) := by
  have hn : deriv L 0 ≠ 0 := dL.deriv.symm ▸ ha.ne'
  let S := hL.hasStrictDerivAt.localInverse _ _ _ hn
  have hS : AnalyticAt ℝ S (L 0) := hL.analyticAt_localInverse hn
  have hleft : ∀ᶠ s in 𝓝 (0 : ℝ), S (L s) = s :=
    hL.hasStrictDerivAt.eventually_left_inverse hn
  have hS0 : S (L 0) = 0 := hleft.self_of_nhds
  have dS : HasDerivAt S a⁻¹ (L 0) := by
    rw [← dL.deriv]
    exact (hL.hasStrictDerivAt.to_localInverse hn).hasDerivAt
  have dWS : HasDerivAt (W ∘ S) (b / a) (L 0) := by
    rw [div_eq_mul_inv]
    exact dW.comp_of_eq _ dS hS0.symm
  refine ⟨S, hS0, hS.continuousAt, hleft, hL.hasStrictDerivAt.eventually_right_inverse hn,
    ?_, dWS, ?_, ?_⟩
  · obtain ⟨d, hd, hm⟩ := strictMonoOn_around_st hS dS (inv_pos.mpr ha)
    have hI : Set.Icc (L 0 - d) (L 0 + d) ∈ 𝓝 (L 0) :=
      Icc_mem_nhds (sub_lt_self _ hd) (lt_add_of_pos_right _ hd)
    filter_upwards [hI] with l hl
    simpa only [hS0] using hm.lt_iff_lt (mem_of_mem_nhds hI) hl
  · rw [div_eq_mul_inv]
    exact dE.comp_of_eq _ dS hS0.symm
  · have hWS := hW.comp_of_eq hS hS0
    obtain ⟨d, hd, hm⟩ := strictMonoOn_around_st hWS dWS (div_pos hb ha)
    have hden : AnalyticAt ℝ (fun t : ℝ => Real.pi * t) (L 0) := by fun_prop
    have hnz := (mul_pos Real.pi_pos hl).ne'
    have hq := dWS.fun_div (hasDerivAt_const_mul (x := L 0) Real.pi) hnz
    have hpos : 0 < (b/a * (Real.pi * L 0) - (W ∘ S) (L 0) * Real.pi) /
        (Real.pi * L 0) ^ 2 := by
      rw [Function.comp_apply, hS0]
      rw [show (b/a - W 0/L 0)/(2*Real.pi*L 0) =
          (b/a * (Real.pi * L 0) - W 0 * Real.pi) / (Real.pi * L 0) ^ 2 * (1 / 2) by
        field_simp [Real.pi_ne_zero]] at hs
      exact pos_of_mul_pos_left hs (by positivity)
    obtain ⟨e, he, hst⟩ := strictMonoOn_around_st (hWS.fun_div hden hnz) hq hpos
    exact ⟨min d e, lt_min hd he,
      hm.mono (Set.Icc_subset_Icc (sub_le_self _ hd.le) (add_le_add_right (min_le_left _ _) _)),
      hst.mono (Set.Icc_subset_Icc (sub_le_self _ he.le) (add_le_add_right (min_le_right _ _) _))⟩

#print axioms branch_st

end Karman.Wake
