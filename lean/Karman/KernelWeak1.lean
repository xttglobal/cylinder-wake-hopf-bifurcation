import Karman.WeakPartials
import Karman.ZDensityConst

/-! # Weak identities against Lipschitz tests inside Ω (A1 of `notes/lean/kernel-weak-spec.md`)

`Weak i f g` (Statement.lean) tests against smooth real functions with compact support in Ω. Here it is
extended to Lipschitz tests with compact support in Ω:

* `weak_lip_real`: for ψ : Point → ℝ Lipschitz, `HasCompactSupport ψ`, `tsupport ψ ⊆ Ω`,
  ∫ ∂ᵢψ • f ∂dx = −∫ ψ • g ∂dx (∂ᵢψ = `partialD i ψ`, the classical partial, defined a.e. by Rademacher).
* `weak_lip`: the same for Ψ : Point → ℂ Lipschitz, in the product form ∫ ∂ᵢΨ · f = −∫ Ψ · g.
* `weak_zero`: the integrand ∂ᵢΨ · f + Ψ · g is dx-integrable and has integral 0.

Route: mollify. ψₙ = ρₙ ⋆ ψ with ρₙ a normed bump of radius δ/(n+1), δ such that the closed δ-neighbourhood K
of tsupport ψ lies in Ω. ψₙ is smooth with tsupport in K; ∂ᵢψₙ = ρₙ ⋆ ∂ᵢψ (Mathlib's derivative of a
convolution plus `WeakPartials.lip_ibp`); ψₙ → ψ everywhere and ∂ᵢψₙ → ∂ᵢψ a.e. (Lebesgue differentiation),
|ψₙ| ≤ sup|ψ|, |∂ᵢψₙ| ≤ Lip ψ; dominated convergence on K, where f and g are integrable.
-/

noncomputable section
namespace Karman.Wake
namespace KW
open MeasureTheory Filter Set Metric
open scoped Topology Convolution ContDiff ComplexConjugate NNReal

local instance isAddHaar_pt : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

lemma dx_restrict_Ω : dx.restrict Ω = dx := by
  unfold dx; rw [Measure.restrict_restrict WeakPartials.isOpen_Ω'.measurableSet, inter_self]

lemma aesm_of_lio {f : Point → ℂ} (hf : LocallyIntegrableOn f Ω dx) : AEStronglyMeasurable f dx := by
  have h := hf.aestronglyMeasurable
  rwa [dx_restrict_Ω] at h

lemma norm_axis_le' (i : Idx) : ‖axis i‖ ≤ 1 := by
  fin_cases i <;> simp [axis]

lemma norm_pd_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : Point → E} {L : ℝ≥0}
    (hΨ : LipschitzWith L Ψ) (i : Idx) (x : Point) : ‖partialD i Ψ x‖ ≤ L := by
  unfold partialD
  calc ‖fderiv ℝ Ψ x (axis i)‖ ≤ ‖fderiv ℝ Ψ x‖ * ‖axis i‖ := (fderiv ℝ Ψ x).le_opNorm _
    _ ≤ L * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hΨ) (norm_axis_le' i) (norm_nonneg _) L.2
    _ = L := mul_one _

lemma pd_zero' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : Point → E} (i : Idx) {x : Point}
    (hx : x ∉ tsupport Ψ) : partialD i Ψ x = 0 := by
  have : fderiv ℝ Ψ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ (Function.mem_support.mpr h))
  simp [partialD, this]

lemma measurable_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] (Ψ : Point → E) (i : Idx) : Measurable (partialD i Ψ) :=
  measurable_fderiv_apply_const ℝ Ψ (axis i)

/-- F bounded and a.e.-strongly measurable, zero off a compact K ⊆ Ω, times G locally integrable on Ω. -/
lemma integrable_bdd_cpt {F G : Point → ℂ} (hF : AEStronglyMeasurable F dx) {C : ℝ} (hb : ∀ x, ‖F x‖ ≤ C)
    {K : Set Point} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hz : ∀ x, x ∉ K → F x = 0)
    (hG : LocallyIntegrableOn G Ω dx) : Integrable (fun x => F x * G x) dx := by
  have h1 : Integrable (K.indicator G) dx :=
    (hG.integrableOn_compact_subset hKΩ hK).integrable_indicator hK.measurableSet
  have h2 := h1.bdd_mul hF (ae_of_all _ hb)
  refine h2.congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx, hz x hx, zero_mul, mul_zero]

/-! ## The bump sequence -/

/-- Bumps at 0 of outer radius δ/(n+1) and inner radius δ/(2(n+1)). -/
def bumpSeq (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : ContDiffBump (0 : Point) :=
  ⟨δ / (2 * ((n : ℝ) + 1)), δ / ((n : ℝ) + 1), by positivity, by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) h1]
    nlinarith⟩

lemma bumpSeq_rOut (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : (bumpSeq δ hδ n).rOut = δ / ((n : ℝ) + 1) := rfl

lemma bumpSeq_tendsto (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n => (bumpSeq δ hδ n).rOut) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  simp only [mul_zero] at this
  refine this.congr fun n => ?_
  rw [bumpSeq_rOut, mul_one_div]

lemma bumpSeq_ratio (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, (bumpSeq δ hδ n).rOut ≤ 2 * (bumpSeq δ hδ n).rIn :=
  Eventually.of_forall fun n => by
    show δ / ((n : ℝ) + 1) ≤ 2 * (δ / (2 * ((n : ℝ) + 1)))
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]

lemma bumpSeq_rOut_le (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : (bumpSeq δ hδ n).rOut ≤ δ := by
  rw [bumpSeq_rOut]
  exact div_le_self hδ.le (by linarith [n.cast_nonneg (α := ℝ)])

/-! ## Mollified tests -/

lemma moll_abs_le (ρ : ContDiffBump (0 : Point)) {g : Point → ℝ} (hg : AEStronglyMeasurable g volume) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) (x : Point) :
    |(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have h2 := dist_convolution_le (μ := volume) (x₀ := x) (z₀ := (0 : ℝ)) (R := ρ.rOut) hM0
    ρ.support_normed_eq.subset ρ.nonneg_normed ρ.integral_normed hg
    (fun y _ => by rw [Real.dist_eq, sub_zero]; exact hM y)
  rwa [Real.dist_eq, sub_zero] at h2


section Moll
variable {ψ : Point → ℝ} {L : ℝ≥0} (hψ : LipschitzWith L ψ) (hc : HasCompactSupport ψ)
include hψ

/-- Derivative of the mollification: ∂ᵢ(ρ ⋆ ψ) = ρ ⋆ ∂ᵢψ. -/
lemma pd_moll (ρ : ContDiffBump (0 : Point)) (i : Idx) (x : Point) :
    partialD i (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] partialD i ψ) x := by
  set f := ρ.normed volume
  have hf : ContDiff ℝ ∞ f := ρ.contDiff_normed
  have hcf : HasCompactSupport f := ρ.hasCompactSupport_normed
  have hU : LocallyIntegrable ψ volume := hψ.continuous.locallyIntegrable
  have hd := hcf.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hf.of_le (by simp)) hU x
  set L' := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL Point
  have hint : Integrable (fun t => L' (fderiv ℝ f t) (ψ (x - t))) volume :=
    (hcf.fderiv ℝ).convolutionExists_left L' (hf.continuous_fderiv (by simp)) hU x
  have e0 : partialD i (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x =
      ∫ t, partialD i f t * ψ (x - t) := by
    unfold partialD
    rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hint]
    rfl
  have e1 : (∫ t, partialD i f t * ψ (x - t)) = ∫ y, partialD i f (x - y) * ψ y := by
    rw [← integral_sub_left_eq_self (fun y => partialD i f (x - y) * ψ y) volume x]
    simp
  have hη : ContDiff ℝ ∞ (fun y => f (x - y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hcη : HasCompactSupport (fun y => f (x - y)) := hcf.comp_homeomorph (Homeomorph.subLeft x)
  have e2 : (∫ y, partialD i f (x - y) * ψ y) = -∫ y, partialD i (fun y => f (x - y)) y * ψ y := by
    rw [← integral_neg]
    congr 1; funext y
    rw [ZDens.partialD_comp_sub (hf.differentiable (by simp)) x i y, neg_mul, neg_neg]
  have e3 := WeakPartials.lip_ibp hψ hη hcη i
  rw [e0, e1, e2, e3, neg_neg, convolution_lsmul_swap]
  rfl

end Moll

/-! ## A1, real tests -/

/-- **Weak identity against a real Lipschitz test with compact support in Ω.** -/
theorem weak_lip_real {i : Idx} {f g : Point → ℂ} (h : Weak i f g) {ψ : Point → ℝ} {L : ℝ≥0}
    (hψ : LipschitzWith L ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    ∫ x, partialD i ψ x • f x ∂dx = -∫ x, ψ x • g x ∂dx := by
  obtain ⟨δ, hδ, hKΩ⟩ := hc.isCompact.exists_cthickening_subset_open WeakPartials.isOpen_Ω' hs
  set K := cthickening δ (tsupport ψ) with hKdef
  have hK : IsCompact K := hc.isCompact.cthickening
  set φ := bumpSeq δ hδ
  set ψn : ℕ → Point → ℝ := fun n => (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  have hU : LocallyIntegrable ψ volume := hψ.continuous.locallyIntegrable
  have hcd : ∀ n, ContDiff ℝ ∞ (ψn n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (n := ⊤) (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed hU
  have hcs : ∀ n, HasCompactSupport (ψn n) := fun n =>
    (φ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc
  have htsK : ∀ n, tsupport (ψn n) ⊆ K := by
    intro n
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    obtain ⟨a, ha, s, hs', rfl⟩ := Set.mem_add.1 (support_convolution_subset _ hx)
    rw [(φ n).support_normed_eq, mem_ball, dist_zero_right] at ha
    refine mem_cthickening_of_dist_le (a + s) s δ (tsupport ψ) (subset_tsupport _ hs') ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact ha.le.trans (bumpSeq_rOut_le δ hδ n)
  have hφ := bumpSeq_tendsto δ hδ
  have h'φ := bumpSeq_ratio δ hδ
  have hpdli := WeakPartials.lip_pd_li hψ i
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hMabs : ∀ x, |ψ x| ≤ M := fun x => by rw [← Real.norm_eq_abs]; exact hM x
  have hLabs : ∀ x, |partialD i ψ x| ≤ L := fun x => by rw [← Real.norm_eq_abs]; exact norm_pd_le hψ i x
  have hψnb : ∀ n x, |ψn n x| ≤ M := fun n x =>
    moll_abs_le (φ n) hψ.continuous.aestronglyMeasurable hMabs x
  have hdnb : ∀ n x, |partialD i (ψn n) x| ≤ L := fun n x => by
    rw [pd_moll hψ]
    exact moll_abs_le (φ n) (measurable_pd ψ i).aestronglyMeasurable hLabs x
  have hfm := aesm_of_lio h.1
  have hgm := aesm_of_lio h.2.1
  have hfK : IntegrableOn f K dx := h.1.integrableOn_compact_subset hKΩ hK
  have hgK : IntegrableOn g K dx := h.2.1.integrableOn_compact_subset hKΩ hK
  -- left side
  have LT : Tendsto (fun n => ∫ x, partialD i (ψn n) x • f x ∂dx) atTop
      (𝓝 (∫ x, partialD i ψ x • f x ∂dx)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun x => (L : ℝ) * ‖f x‖)
      (fun n => ((WeakPartials.pd_cont (hcd n) i).aestronglyMeasurable.smul hfm))
      (IntegrableOn.integrable_indicator (hfK.norm.const_mul (L : ℝ)) hK.measurableSet) (fun n => ?_) ?_
    · refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hdnb n x) (norm_nonneg _)
      · rw [indicator_of_notMem hx, WeakPartials.pd_zero i fun h' => hx (htsK n h'), zero_smul, norm_zero]
    · filter_upwards [ae_restrict_of_ae (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
        (μ := volume) hφ h'φ hpdli)] with x hx
      have e : (fun n => partialD i (ψn n) x • f x) =
          fun n => ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] partialD i ψ) x • f x := by
        funext n; rw [pd_moll hψ]
      rw [e]
      exact hx.smul_const (f x)
  -- right side
  have RT : Tendsto (fun n => ∫ x, ψn n x • g x ∂dx) atTop (𝓝 (∫ x, ψ x • g x ∂dx)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun x => M * ‖g x‖)
      (fun n => ((hcd n).continuous.aestronglyMeasurable.smul hgm))
      (IntegrableOn.integrable_indicator (hgK.norm.const_mul M) hK.measurableSet) (fun n => ?_) ?_
    · refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψnb n x) (norm_nonneg _)
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h' => hx (htsK n h'), zero_smul,
          norm_zero]
    · refine ae_of_all _ fun x => ?_
      exact (ContDiffBump.convolution_tendsto_right_of_continuous hφ hψ.continuous x).smul_const (g x)
  have E : (fun n => ∫ x, partialD i (ψn n) x • f x ∂dx) = fun n => -∫ x, ψn n x • g x ∂dx := by
    funext n
    exact h.2.2 (ψn n) (hcd n) (hcs n) ((htsK n).trans hKΩ)
  rw [E] at LT
  exact tendsto_nhds_unique LT RT.neg

/-! ## A1, complex tests -/

lemma re_lip {Ψ : Point → ℂ} {L : ℝ≥0} (hΨ : LipschitzWith L Ψ) : LipschitzWith L fun x => (Ψ x).re :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact hΨ.dist_le_mul x y)

lemma im_lip {Ψ : Point → ℂ} {L : ℝ≥0} (hΨ : LipschitzWith L Ψ) : LipschitzWith L fun x => (Ψ x).im :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm]; exact hΨ.dist_le_mul x y)

lemma pd_re_im {Ψ : Point → ℂ} {x : Point} (hd : DifferentiableAt ℝ Ψ x) (i : Idx) :
    partialD i Ψ x = ((partialD i (fun y => (Ψ y).re) x : ℝ) : ℂ) +
      ((partialD i (fun y => (Ψ y).im) x : ℝ) : ℂ) * Complex.I := by
  have hre : HasFDerivAt (fun y => (Ψ y).re) (Complex.reCLM.comp (fderiv ℝ Ψ x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hd.hasFDerivAt
  have him : HasFDerivAt (fun y => (Ψ y).im) (Complex.imCLM.comp (fderiv ℝ Ψ x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hd.hasFDerivAt
  unfold partialD
  rw [hre.fderiv, him.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  exact (Complex.re_add_im _).symm

/-- Support facts for a complex test and its real and imaginary parts. -/
lemma tsupport_re_sub (Ψ : Point → ℂ) : tsupport (fun x => (Ψ x).re) ⊆ tsupport Ψ :=
  closure_mono fun x hx h0 => hx (by simp only; rw [h0, Complex.zero_re])

lemma tsupport_im_sub (Ψ : Point → ℂ) : tsupport (fun x => (Ψ x).im) ⊆ tsupport Ψ :=
  closure_mono fun x hx h0 => hx (by simp only; rw [h0, Complex.zero_im])

/-- `(∂ᵢa) · f` is integrable for a a real Lipschitz function vanishing off tsupport Ψ ⊆ Ω compact. -/
lemma integrable_pd_mul {a : Point → ℝ} {L : ℝ≥0} (ha : LipschitzWith L a) {K : Set Point} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (haK : tsupport a ⊆ K) (i : Idx) {f : Point → ℂ} (hf : LocallyIntegrableOn f Ω dx) :
    Integrable (fun x => ((partialD i a x : ℝ) : ℂ) * f x) dx :=
  integrable_bdd_cpt (Complex.measurable_ofReal.comp (measurable_pd a i)).aestronglyMeasurable
    (C := L) (fun x => by rw [Complex.norm_real]; exact norm_pd_le ha i x) hK hKΩ
    (fun x hx => by rw [pd_zero' i fun h => hx (haK h), Complex.ofReal_zero]) hf

lemma integrable_val_mul {a : Point → ℝ} (hac : Continuous a) {K : Set Point} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (haK : tsupport a ⊆ K) {f : Point → ℂ} (hf : LocallyIntegrableOn f Ω dx) :
    Integrable (fun x => (a x : ℂ) * f x) dx := by
  have hcs : HasCompactSupport a := HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport a).trans haK)
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hac
  exact integrable_bdd_cpt (Complex.continuous_ofReal.comp hac).aestronglyMeasurable (C := M)
    (fun x => by rw [Complex.norm_real]; exact hM x) hK hKΩ
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport fun h => hx (haK h), Complex.ofReal_zero]) hf

/-- **Weak identity against a complex Lipschitz test with compact support in Ω**, product form. -/
theorem weak_lip {i : Idx} {f g : Point → ℂ} (h : Weak i f g) {Ψ : Point → ℂ} {L : ℝ≥0}
    (hΨ : LipschitzWith L Ψ) (hc : HasCompactSupport Ψ) (hs : tsupport Ψ ⊆ Ω) :
    ∫ x, partialD i Ψ x * f x ∂dx = -∫ x, Ψ x * g x ∂dx := by
  set a := fun x => (Ψ x).re
  set b := fun x => (Ψ x).im
  have ha := re_lip hΨ
  have hb := im_lip hΨ
  have hca : HasCompactSupport a := hc.comp_left (g := Complex.re) Complex.zero_re
  have hcb : HasCompactSupport b := hc.comp_left (g := Complex.im) Complex.zero_im
  have hta : tsupport a ⊆ tsupport Ψ := tsupport_re_sub Ψ
  have htb : tsupport b ⊆ tsupport Ψ := tsupport_im_sub Ψ
  have hK := hc.isCompact
  have wa := weak_lip_real h ha hca (hta.trans hs)
  have wb := weak_lip_real h hb hcb (htb.trans hs)
  simp only [Complex.real_smul] at wa wb
  have i1 := integrable_pd_mul ha hK hs hta i h.1
  have i2 := integrable_pd_mul hb hK hs htb i h.1
  have i3 := integrable_val_mul ha.continuous hK hs hta h.2.1
  have i4 := integrable_val_mul hb.continuous hK hs htb h.2.1
  have eL : (∫ x, partialD i Ψ x * f x ∂dx) =
      ∫ x, (((partialD i a x : ℝ) : ℂ) * f x + Complex.I * (((partialD i b x : ℝ) : ℂ) * f x)) ∂dx := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hΨ.ae_differentiableAt] with x hx
    rw [pd_re_im hx i]; ring
  have eR : (∫ x, Ψ x * g x ∂dx) = ∫ x, ((a x : ℂ) * g x + Complex.I * ((b x : ℂ) * g x)) ∂dx := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show Ψ x * g x = ((Ψ x).re : ℂ) * g x + Complex.I * (((Ψ x).im : ℂ) * g x)
    conv_lhs => rw [← Complex.re_add_im (Ψ x)]
    ring
  rw [eL, eR, integral_add i1 (i2.const_mul _), integral_add i3 (i4.const_mul _), integral_const_mul,
    integral_const_mul, wa, wb]
  ring

/-- The integrand ∂ᵢΨ · f + Ψ · g is integrable with integral 0. -/
theorem weak_zero {i : Idx} {f g : Point → ℂ} (h : Weak i f g) {Ψ : Point → ℂ} {L : ℝ≥0}
    (hΨ : LipschitzWith L Ψ) (hc : HasCompactSupport Ψ) (hs : tsupport Ψ ⊆ Ω) :
    Integrable (fun x => partialD i Ψ x * f x + Ψ x * g x) dx ∧
      ∫ x, (partialD i Ψ x * f x + Ψ x * g x) ∂dx = 0 := by
  have hK := hc.isCompact
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hΨ.continuous
  have i1 : Integrable (fun x => partialD i Ψ x * f x) dx :=
    integrable_bdd_cpt (measurable_pd Ψ i).aestronglyMeasurable (C := L) (fun x => norm_pd_le hΨ i x) hK hs
      (fun x hx => pd_zero' i hx) h.1
  have i2 : Integrable (fun x => Ψ x * g x) dx :=
    integrable_bdd_cpt hΨ.continuous.aestronglyMeasurable (C := M) hM hK hs
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) h.2.1
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, weak_lip h hΨ hc hs]
  ring

end KW
end Karman.Wake

#print axioms Karman.Wake.KW.weak_lip_real
#print axioms Karman.Wake.KW.weak_lip
#print axioms Karman.Wake.KW.weak_zero
