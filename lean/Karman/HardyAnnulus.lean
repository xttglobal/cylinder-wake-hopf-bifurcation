import Karman.AnnulusIneq
import Karman.Hardy1D

/-!
# The exterior Hardy inequality on the annuli 1 < r < R

For a C¹ field φ vanishing on the circle r = 1:
∫_{1<r<R} |φ|²/(r(1 + log r))² ≤ 4∫_{1<r<R} |∇φ|², uniformly in R. Letting R → ∞ gives
‖v/(r(1 + log r))‖_{2,Ω} ≤ 2‖∇v‖_{2,Ω}, the inequality carried by the factor 2 of paper line 672
(2‖r(1 + log r)f‖_{2,D} ≤ ρ_w) and the ½ of D_R (line 899). Proof: `hardy_radial` on every ray, summed over the
components, then polar coordinates and Tonelli.
-/

namespace Karman.Wake
namespace Annulus
open MeasureTheory Set Filter Real
open scoped Topology NNReal ENNReal Interval

variable {φ : Point → Idx → ℝ}

/-- A continuous function, nonnegative on [1, R]: its lintegral over (1, R) is the real interval integral. -/
lemma lintegral_Ioo_eq {g : ℝ → ℝ} {R : ℝ} (hR : 1 ≤ R) (hg : ContinuousOn g (Icc 1 R))
    (h0 : ∀ r ∈ Icc 1 R, 0 ≤ g r) :
    ∫⁻ r in Ioo 1 R, ENNReal.ofReal (g r) = ENNReal.ofReal (∫ r in (1 : ℝ)..R, g r) := by
  rw [intervalIntegral.integral_of_le hR, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal ((hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self)]
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => h0 r ⟨hr.1.le, hr.2⟩

/-- Hardy on one ray, summed over the two components. -/
lemma hardy_ray (hφ : ContDiff ℝ 1 φ) (h1 : ∀ x, radius x = 1 → φ x = 0) {R : ℝ} (hR : 1 ≤ R) (θ : ℝ) :
    ∫ r in (1 : ℝ)..R, normSq φ (pol r θ) / (r * (1 + Real.log r) ^ 2) ≤
      4 * ∫ r in (1 : ℝ)..R, r * Dr φ r θ := by
  have hd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hcd : Continuous (fun x => fderiv ℝ φ x) := hφ.continuous_fderiv one_ne_zero
  have hpart : ∀ i k, Continuous (fun r : ℝ => partialD i φ (pol r θ) k) := fun i k =>
    (continuous_apply k).comp (((hcd.clm_apply continuous_const).comp
      (continuous_pol.comp (continuous_id.prodMk continuous_const))))
  -- each component
  have hk : ∀ k : Idx, ∫ r in (1 : ℝ)..R, φ (pol r θ) k ^ 2 / (r * (1 + Real.log r) ^ 2) ≤
      4 * ∫ r in (1 : ℝ)..R, r * (cos θ * partialD 0 φ (pol r θ) k + sin θ * partialD 1 φ (pol r θ) k) ^ 2 := by
    intro k
    refine hardy_radial hR (fun r _ => ?_) ?_ ?_
    · have hpol : HasDerivAt (fun r : ℝ => pol r θ) ((cos θ, sin θ) : Point) r := by
        have := ((hasDerivAt_id r).mul_const (cos θ)).prodMk ((hasDerivAt_id r).mul_const (sin θ))
        simpa [pol] using this
      have hc := (hd (pol r θ)).hasFDerivAt.comp_hasDerivAt r hpol
      have hk' := hasDerivAt_pi.1 hc k
      rw [fderiv_apply_pair] at hk'
      exact hk'
    · exact (((continuous_const.mul (hpart 0 k)).add (continuous_const.mul (hpart 1 k)))).continuousOn
    · exact congrFun (h1 _ (radius_pol zero_le_one θ)) k
  have i1 : ∀ k : Idx, IntervalIntegrable (fun r => φ (pol r θ) k ^ 2 / (r * (1 + Real.log r) ^ 2))
      volume 1 R := fun k => by
    refine ContinuousOn.intervalIntegrable fun r hr => ?_
    rw [uIcc_of_le hR] at hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hl : 0 < 1 + Real.log r := by linarith [Real.log_nonneg hr.1]
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div ?_ (continuousAt_id.mul ((continuousAt_const.add
      (Real.continuousAt_log hr0.ne')).pow 2)) (mul_pos hr0 (pow_pos hl 2)).ne'
    exact ((continuous_apply k).comp (hd.continuous.comp (continuous_pol.comp
      (continuous_id.prodMk continuous_const)))).continuousAt.pow 2
  have i2 : ∀ k : Idx, IntervalIntegrable (fun r => r * (cos θ * partialD 0 φ (pol r θ) k +
      sin θ * partialD 1 φ (pol r θ) k) ^ 2) volume 1 R := fun k =>
    (continuous_id.mul (((continuous_const.mul (hpart 0 k)).add
      (continuous_const.mul (hpart 1 k))).pow 2)).intervalIntegrable _ _
  have eL : ∫ r in (1 : ℝ)..R, normSq φ (pol r θ) / (r * (1 + Real.log r) ^ 2) =
      ∑ k : Idx, ∫ r in (1 : ℝ)..R, φ (pol r θ) k ^ 2 / (r * (1 + Real.log r) ^ 2) := by
    rw [← intervalIntegral.integral_finset_sum fun k _ => i1 k]
    congr 1; funext r; simp only [normSq, Finset.sum_div]
  have eR : ∫ r in (1 : ℝ)..R, r * Dr φ r θ = ∑ k : Idx, ∫ r in (1 : ℝ)..R,
      r * (cos θ * partialD 0 φ (pol r θ) k + sin θ * partialD 1 φ (pol r θ) k) ^ 2 := by
    rw [← intervalIntegral.integral_finset_sum fun k _ => i2 k]
    congr 1; funext r; simp only [Dr, Finset.mul_sum]
  rw [eL, eR, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hk k

/-- **The exterior Hardy inequality on 1 < r < R.** -/
theorem hardy_annulus (hφ : ContDiff ℝ 1 φ) (h1 : ∀ x, radius x = 1 → φ x = 0) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ x in annulus R, ENNReal.ofReal (normSq φ x / (radius x * (1 + Real.log (radius x))) ^ 2) ≤
      4 * ∫⁻ x in annulus R, ENNReal.ofReal (gradSq φ x) := by
  have hc : Continuous φ := hφ.continuous
  -- the two sides in polar coordinates
  set G : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (normSq φ (pol p.1 p.2) / (p.1 * (1 + Real.log p.1) ^ 2))
  set H : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1 * Dr φ p.1 p.2)
  have hL : ∫⁻ x in annulus R, ENNReal.ofReal (normSq φ x / (radius x * (1 + Real.log (radius x))) ^ 2) =
      ∫⁻ p in P R, G p := by
    rw [lintegral_annulus]
    refine setLIntegral_congr_fun (measurableSet_P R) fun p hp => ?_
    have hr0 : 0 < p.1 := lt_trans one_pos hp.1.1
    rw [radius_pol hr0.le, ← ENNReal.ofReal_mul hr0.le]
    congr 1
    have hl : 0 < 1 + Real.log p.1 := by linarith [Real.log_nonneg hp.1.1.le]
    field_simp
  have hRgt : ∫⁻ p in P R, H p ≤ ∫⁻ x in annulus R, ENNReal.ofReal (gradSq φ x) := by
    rw [lintegral_annulus]
    refine setLIntegral_mono' (measurableSet_P R) fun p hp => ?_
    have hr0 : 0 < p.1 := lt_trans one_pos hp.1.1
    rw [← ENNReal.ofReal_mul hr0.le, gradSq_pol]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Dt_nonneg (φ := φ) _ _)) hr0.le)
  -- measurability
  have hGm : Measurable G := by
    have h1 : Measurable (fun p : ℝ × ℝ => normSq φ (pol p.1 p.2)) :=
      (Finset.measurable_sum _ fun k _ => ((continuous_apply k).comp hc).measurable.pow_const 2).comp
        continuous_pol.measurable
    refine (h1.div (measurable_fst.mul ((measurable_const.add
      (Real.measurable_log.comp measurable_fst)).pow_const 2))).ennreal_ofReal
  have hHm : Measurable H := (measurable_fst.mul measurable_Dr).ennreal_ofReal
  -- Tonelli with θ outside
  rw [hL]
  refine le_trans ?_ (mul_le_mul_left' hRgt 4)
  rw [restrict_P, lintegral_prod_symm' _ hGm, lintegral_prod_symm' _ hHm, ← lintegral_const_mul _
    (hHm.lintegral_prod_left' (μ := volume.restrict (Ioo 1 R)))]
  refine lintegral_mono fun θ => ?_
  have hpos : ∀ r ∈ Icc (1 : ℝ) R, 0 < r := fun r hr => by linarith [hr.1]
  have hlog : ∀ r ∈ Icc (1 : ℝ) R, 0 < 1 + Real.log r := fun r hr => by
    linarith [Real.log_nonneg hr.1]
  have hcd : Continuous (fun x => fderiv ℝ φ x) := hφ.continuous_fderiv one_ne_zero
  have hpart : ∀ i k, Continuous (fun r : ℝ => partialD i φ (pol r θ) k) := fun i k =>
    (continuous_apply k).comp (((hcd.clm_apply continuous_const).comp
      (continuous_pol.comp (continuous_id.prodMk continuous_const))))
  have hN : Continuous (fun r : ℝ => normSq φ (pol r θ)) :=
    continuous_finset_sum _ fun k _ => ((continuous_apply k).comp (hc.comp
      (continuous_pol.comp (continuous_id.prodMk continuous_const)))).pow 2
  have hD : Continuous (fun r : ℝ => Dr φ r θ) := by
    unfold Dr
    exact continuous_finset_sum _ fun k _ =>
      ((continuous_const.mul (hpart 0 k)).add (continuous_const.mul (hpart 1 k))).pow 2
  have eG : ∫⁻ r in Ioo 1 R, G (r, θ) =
      ENNReal.ofReal (∫ r in (1 : ℝ)..R, normSq φ (pol r θ) / (r * (1 + Real.log r) ^ 2)) := by
    refine lintegral_Ioo_eq hR ?_ fun r hr => div_nonneg (normSq_nonneg _)
      (mul_pos (hpos r hr) (pow_pos (hlog r hr) 2)).le
    refine hN.continuousOn.div (continuousOn_id.mul (ContinuousOn.pow (continuousOn_const.add
      (Real.continuousOn_log.mono fun r hr => (hpos r hr).ne')) 2)) fun r hr =>
      (mul_pos (hpos r hr) (pow_pos (hlog r hr) 2)).ne'
  have eH : ∫⁻ r in Ioo 1 R, H (r, θ) = ENNReal.ofReal (∫ r in (1 : ℝ)..R, r * Dr φ r θ) :=
    lintegral_Ioo_eq hR (continuous_id.mul hD).continuousOn fun r hr =>
      mul_nonneg (hpos r hr).le (Dr_nonneg (φ := φ) _ _)
  rw [eG, eH, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (hardy_ray hφ h1 hR θ)

end Annulus
end Karman.Wake

#print axioms Karman.Wake.Annulus.hardy_annulus
