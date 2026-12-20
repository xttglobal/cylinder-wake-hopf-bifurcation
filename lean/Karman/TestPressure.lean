import Karman.Statement
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Pressure gradients annihilate the solenoidal test fields. -/

namespace Karman.Wake
open MeasureTheory
open scoped ContDiff

/-- Apply the same real-linear functional to both components of the test field.
The two differentiated test functions then cancel pointwise. -/
private theorem test_pressure_projection {v : Field ℂ} {p : Pressure ℂ}
    (hv : Test v) (hp : D1 2 p) (L : ℂ →L[ℝ] ℝ) :
    Integrable (fun x => L (v x 0) • p.grad x 0 + L (v x 1) • p.grad x 1) dx ∧
    (∫ x, L (v x 0) • p.grad x 0 + L (v x 1) • p.grad x 1 ∂dx) = 0 := by
  let P (i : Idx) : (Idx → ℂ) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.proj i)
  let φ (i : Idx) := P i ∘ v
  have hd (i : Idx) : ContDiff ℝ ∞ (φ i) := hv.1.continuousLinearMap_comp (P i)
  have hc (i : Idx) : HasCompactSupport (φ i) := hv.2.1.comp_left (map_zero (P i))
  have hs (i : Idx) : tsupport (φ i) ⊆ Ω :=
    (tsupport_comp_subset (map_zero (P i)) v).trans hv.2.2.1
  have hi (i : Idx) : Integrable (fun x => φ i x • p.grad x i) dx := by
    have hg := (hp.1 i).2.1.integrableOn_compact_subset (hs i) (hc i)
    exact (integrableOn_iff_integrable_of_support_subset
      ((Function.support_smul_subset_left (φ i) (fun x => p.grad x i)).trans
        (subset_tsupport (φ i)))).mp (hg.continuousOn_smul (hd i).continuous.continuousOn (hc i))
  have hdφ (i : Idx) (x : Point) : partialD i (φ i) x = L (partialD i v x i) := by
    unfold partialD φ
    rw [fderiv_comp x (P i).differentiableAt (hv.1.differentiable (by simp) x), (P i).fderiv]
    rfl
  have hneg (x : Point) : partialD 0 (φ 0) x • p.p x = -(partialD 1 (φ 1) x • p.p x) := by
    rw [hdφ, hdφ, eq_neg_of_add_eq_zero_left (hv.2.2.2 x), map_neg, neg_smul]
  have hw (i : Idx) := (hp.1 i).2.2 (φ i) (hd i) (hc i) (hs i)
  have hzero := hw 0
  simp_rw [hneg] at hzero
  rw [integral_neg, neg_inj, hw 1] at hzero
  refine ⟨(hi 0).add (hi 1), ?_⟩
  change (∫ x, φ 0 x • p.grad x 0 + φ 1 x • p.grad x 1 ∂dx) = 0
  rw [integral_add (hi 0) (hi 1), ← hzero, neg_add_cancel]

/-- A compactly supported smooth solenoidal test annihilates a weak pressure gradient. -/
theorem test_pressure {v : Field ℂ} {p : Pressure ℂ} (hv : Test v) (hp : D1 2 p) :
    (∫ x, star (v x 0) * p.grad x 0 + star (v x 1) * p.grad x 1 ∂dx) = 0 := by
  obtain ⟨hr, er⟩ := test_pressure_projection hv hp Complex.reCLM
  obtain ⟨hi, ei⟩ := test_pressure_projection hv hp Complex.imCLM
  have hm (z w : ℂ) : star z * w = z.re • w - Complex.I * (z.im • w) := by
    rw [← Complex.re_add_im (star z), Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, sub_mul, Complex.real_smul,
      Complex.real_smul, mul_comm _ Complex.I, mul_assoc]
  calc
    _ = ∫ x, (Complex.reCLM (v x 0) • p.grad x 0 + Complex.reCLM (v x 1) • p.grad x 1) -
        Complex.I * (Complex.imCLM (v x 0) • p.grad x 0 + Complex.imCLM (v x 1) • p.grad x 1)
        ∂dx := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hm, hm, sub_add_sub_comm, ← mul_add]
      rfl
    _ = 0 := by rw [integral_sub hr (hi.const_mul Complex.I), integral_const_mul, er, ei,
                  mul_zero, sub_zero]

#print axioms test_pressure

end Karman.Wake
