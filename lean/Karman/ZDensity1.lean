import Karman.HardyAnnulus

/-!
# Z-density, step 1: the weighted Hardy inequality for complex test fields

Step 1 of `../notes/lean/z-density-spec.md` in its global form (lead's preferred route). With
ρ(x) = r(1 + log r), r = |x|, and the weight w = 1/ρ², every smooth complex field ψ with compact support in Ω
satisfies ∫_Ω w‖ψ‖² ≤ 8(∫_Ω ‖∂₀ψ‖² + ∫_Ω ‖∂₁ψ‖²) (‖·‖ the sup norm on `Idx → ℂ`). Proof: `Annulus.hardy_annulus`
applied to the real and imaginary parts, with R beyond the support. Also: the weighted measure `μw = w dx`
and the comparison ∫_{Ω ∩ {r < R}} g dx ≤ ρ(R)² ∫ g dμw.
-/

noncomputable section
namespace Karman.Wake.ZDens
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal

/-- ρ(x) = r(1 + log r). -/
def rho (x : Point) : ℝ := radius x * (1 + Real.log (radius x))

/-- The Hardy weight w = 1/ρ². -/
def wt (x : Point) : ℝ := 1 / rho x ^ 2

/-- The weighted measure w dx on Ω. -/
def μw : Measure Point := dx.withDensity fun x => ENNReal.ofReal (wt x)

/-- Smooth, compactly supported in Ω (a test field without the divergence condition). -/
def CTest (f : Field ℂ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω

lemma measurable_radius : Measurable radius := Annulus.continuous_radius.measurable

lemma measurableSet_Ω : MeasurableSet Ω := measurable_radius measurableSet_Ioi

lemma measurable_wt : Measurable wt := by
  unfold wt rho
  exact measurable_const.div ((measurable_radius.mul (measurable_const.add
    (Real.measurable_log.comp measurable_radius))).pow_const 2)

lemma lintegral_μw (g : Point → ℝ≥0∞) :
    ∫⁻ x, g x ∂μw = ∫⁻ x, ENNReal.ofReal (wt x) * g x ∂dx :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_wt.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g

lemma wt_nonneg (x : Point) : 0 ≤ wt x := by unfold wt; positivity

lemma rho_pos {x : Point} (hx : x ∈ Ω) : 0 < rho x := by
  have h1 : 1 < radius x := hx
  have := Real.log_nonneg h1.le
  unfold rho; positivity

/-- On Ω ∩ {r < R}, 1 ≤ ρ(R)² w. -/
lemma one_le_rhoR_wt {R : ℝ} {x : Point} (hx : x ∈ Ω) (hxR : radius x < R) :
    1 ≤ (R * (1 + Real.log R)) ^ 2 * wt x := by
  have h1 : 1 < radius x := hx
  have hr0 : 0 < radius x := by linarith
  have hl : 0 ≤ Real.log (radius x) := Real.log_nonneg h1.le
  have hlR : Real.log (radius x) ≤ Real.log R := Real.log_le_log hr0 hxR.le
  have hρ : rho x ≤ R * (1 + Real.log R) := by
    unfold rho
    exact mul_le_mul hxR.le (by linarith) (by linarith) (by linarith)
  have hp := rho_pos hx
  unfold wt
  rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_left₀ hp.le hρ 2

/-- **Local comparison.** ∫_{Ω ∩ {r < R}} g ≤ ρ(R)² ∫ g dμw. -/
theorem lintegral_lt_le (R : ℝ) (g : Point → ℝ≥0∞) :
    ∫⁻ x in {x | radius x < R}, g x ∂dx ≤
      ENNReal.ofReal ((R * (1 + Real.log R)) ^ 2) * ∫⁻ x, g x ∂μw := by
  have hB : MeasurableSet {x : Point | radius x < R} := measurable_radius measurableSet_Iio
  rw [lintegral_μw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hB]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
  by_cases hxR : x ∈ {x : Point | radius x < R}
  · rw [indicator_of_mem hxR, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    calc g x = 1 * g x := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_rhoR_wt hx hxR)
  · rw [indicator_of_notMem hxR]; exact bot_le

/-! ## Real and imaginary parts -/

/-- Componentwise real part. -/
def reL : (Idx → ℂ) →L[ℝ] (Idx → ℝ) := ContinuousLinearMap.pi fun k => Complex.reCLM.comp
  (ContinuousLinearMap.proj k)

/-- Componentwise imaginary part. -/
def imL : (Idx → ℂ) →L[ℝ] (Idx → ℝ) := ContinuousLinearMap.pi fun k => Complex.imCLM.comp
  (ContinuousLinearMap.proj k)

@[simp] lemma reL_apply (z : Idx → ℂ) (k : Idx) : reL z k = (z k).re := rfl
@[simp] lemma imL_apply (z : Idx → ℂ) (k : Idx) : imL z k = (z k).im := rfl

lemma partialD_clm_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (Idx → ℂ) →L[ℝ] F) {f : Field ℂ} (hf : Differentiable ℝ f) (i : Idx) (x : Point) :
    partialD i (fun y => L (f y)) x = L (partialD i f x) := by
  have h : HasFDerivAt (fun y => L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x (hf x).hasFDerivAt
  simp [partialD, h.fderiv]

lemma norm_sq_le_sum (z : Idx → ℂ) : ‖z‖ ^ 2 ≤ ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
  have h : ‖z‖ ≤ Real.sqrt (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
    refine Real.le_sqrt_of_sq_le ?_
    fin_cases k
    · simp only [Fin.zero_eta]; nlinarith [sq_nonneg ‖z 1‖]
    · simp only [Fin.mk_one]; nlinarith [sq_nonneg ‖z 0‖]
  calc ‖z‖ ^ 2 ≤ Real.sqrt (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (by positivity)

lemma normSq_re_im (z : Idx → ℂ) :
    (∑ k, reL z k ^ 2) + ∑ k, imL z k ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
  simp only [Fin.sum_univ_two, reL_apply, imL_apply, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma sum_comp_sq_le (z : Idx → ℂ) : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
  have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z 0) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z 1) 2
  linarith

/-! ## The weighted Hardy inequality -/

lemma ctest_vanish {f : Field ℂ} (hf : CTest f) {x : Point} (hx : x ∉ Ω) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hf.2.2 h)

/-- **Weighted Hardy for smooth complex fields with compact support in Ω.** -/
theorem hardy_ctest {f : Field ℂ} (hf : CTest f) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μw ≤
      8 * (∫⁻ x, ‖partialD 0 f x‖ₑ ^ 2 ∂dx + ∫⁻ x, ‖partialD 1 f x‖ₑ ^ 2 ∂dx) := by
  have hd : Differentiable ℝ f := hf.1.differentiable (by simp)
  set a : Field ℝ := fun y => reL (f y) with ha
  set b : Field ℝ := fun y => imL (f y) with hb
  have ca : ContDiff ℝ 1 a := reL.contDiff.comp (hf.1.of_le (by simp))
  have cb : ContDiff ℝ 1 b := imL.contDiff.comp (hf.1.of_le (by simp))
  have wa : ∀ x, radius x = 1 → a x = 0 := fun x h => by
    simp only [ha, ctest_vanish hf (show x ∉ Ω from fun hx => by
      have : (1 : ℝ) < radius x := hx; linarith), map_zero]
  have wb : ∀ x, radius x = 1 → b x = 0 := fun x h => by
    simp only [hb, ctest_vanish hf (show x ∉ Ω from fun hx => by
      have : (1 : ℝ) < radius x := hx; linarith), map_zero]
  -- R beyond the support
  obtain ⟨C, hC⟩ := hf.2.1.isCompact.exists_bound_of_continuousOn
    Annulus.continuous_radius.continuousOn
  set R : ℝ := max (C + 1) 1 with hRdef
  have hR1 : 1 ≤ R := le_max_right _ _
  have hout : ∀ x, R ≤ radius x → x ∉ tsupport f := fun x hx hs => by
    have h1 := hC x hs
    rw [Real.norm_eq_abs] at h1
    have h2 := le_abs_self (radius x)
    have h3 : C + 1 ≤ R := le_max_left _ _
    linarith
  have hmA : Measurable fun x => ENNReal.ofReal (Annulus.normSq a x / rho x ^ 2) := by
    refine Measurable.ennreal_ofReal (Measurable.div ?_ ?_)
    · exact Finset.measurable_sum _ fun k _ =>
        ((continuous_apply k).comp ca.continuous).measurable.pow_const 2
    · unfold rho
      exact (measurable_radius.mul (measurable_const.add
        (Real.measurable_log.comp measurable_radius))).pow_const 2
  -- the left side, pointwise
  have hL : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μw ≤ ∫⁻ x in Annulus.annulus R,
      (ENNReal.ofReal (Annulus.normSq a x / rho x ^ 2) +
        ENNReal.ofReal (Annulus.normSq b x / rho x ^ 2)) := by
    rw [lintegral_μw, ← lintegral_indicator (Annulus.measurableSet_annulus R)]
    refine le_trans ?_ (lintegral_mono' (μ := dx) (ν := volume) Measure.restrict_le_self le_rfl)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
    by_cases hxA : x ∈ Annulus.annulus R
    · rw [indicator_of_mem hxA, ← ENNReal.ofReal_add
        (div_nonneg (Annulus.normSq_nonneg _) (sq_nonneg _))
        (div_nonneg (Annulus.normSq_nonneg _) (sq_nonneg _)), ← ofReal_norm, ← ENNReal.ofReal_pow
        (norm_nonneg _), ← ENNReal.ofReal_mul (wt_nonneg x)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp := rho_pos hx
      have e1 := normSq_re_im (f x)
      have e2 := norm_sq_le_sum (f x)
      unfold Annulus.normSq
      simp only [ha, hb]
      unfold wt
      rw [← add_div, e1, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right e2 (by positivity)
    · rw [indicator_of_notMem hxA]
      have hxR : R ≤ radius x := by
        by_contra h; push Not at h; exact hxA ⟨hx, h⟩
      rw [image_eq_zero_of_notMem_tsupport (hout x hxR)]
      simp
  -- the right side, pointwise
  have hpt : ∀ x, ENNReal.ofReal (Annulus.gradSq a x) + ENNReal.ofReal (Annulus.gradSq b x) ≤
      2 * ‖partialD 0 f x‖ₑ ^ 2 + 2 * ‖partialD 1 f x‖ₑ ^ 2 := fun x => by
    rw [← ENNReal.ofReal_add (Annulus.gradSq_nonneg (φ := a) x) (Annulus.gradSq_nonneg (φ := b) x)]
    have e : ∀ i : Idx, (2 : ℝ≥0∞) * ‖partialD i f x‖ₑ ^ 2 =
        ENNReal.ofReal (2 * ‖partialD i f x‖ ^ 2) := fun i => by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      norm_num
    rw [e 0, e 1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold Annulus.gradSq
    simp only [ha, hb, partialD_clm_comp reL hd, partialD_clm_comp imL hd, Fin.sum_univ_two]
    have s0 := normSq_re_im (partialD 0 f x)
    have s1 := normSq_re_im (partialD 1 f x)
    have t0 := sum_comp_sq_le (partialD 0 f x)
    have t1 := sum_comp_sq_le (partialD 1 f x)
    simp only [Fin.sum_univ_two] at s0 s1
    linarith
  have hHa := Annulus.hardy_annulus ca wa hR1
  have hHb := Annulus.hardy_annulus cb wb hR1
  have hmg : ∀ φ : Field ℝ, Measurable fun x => ENNReal.ofReal (Annulus.gradSq φ x) := fun φ =>
    Annulus.measurable_gradSq.ennreal_ofReal
  have hmd : ∀ i : Idx, Measurable fun x => ‖partialD i f x‖ₑ ^ 2 := fun i =>
    ((hf.1.continuous_fderiv (by simp)).clm_apply continuous_const).enorm.measurable.pow_const 2
  calc ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μw ≤ _ := hL
    _ = (∫⁻ x in Annulus.annulus R, ENNReal.ofReal (Annulus.normSq a x / rho x ^ 2)) +
        ∫⁻ x in Annulus.annulus R, ENNReal.ofReal (Annulus.normSq b x / rho x ^ 2) :=
      lintegral_add_left hmA _
    _ ≤ 4 * (∫⁻ x in Annulus.annulus R, ENNReal.ofReal (Annulus.gradSq a x)) +
        4 * ∫⁻ x in Annulus.annulus R, ENNReal.ofReal (Annulus.gradSq b x) := add_le_add hHa hHb
    _ = 4 * ∫⁻ x in Annulus.annulus R,
        (ENNReal.ofReal (Annulus.gradSq a x) + ENNReal.ofReal (Annulus.gradSq b x)) := by
      rw [lintegral_add_left (hmg a), mul_add]
    _ ≤ 4 * ∫⁻ x, (2 * ‖partialD 0 f x‖ₑ ^ 2 + 2 * ‖partialD 1 f x‖ₑ ^ 2) ∂dx := by
      gcongr 4 * ?_
      exact lintegral_mono' (Measure.restrict_mono (fun x hx => hx.1) le_rfl) hpt
    _ = 8 * (∫⁻ x, ‖partialD 0 f x‖ₑ ^ 2 ∂dx + ∫⁻ x, ‖partialD 1 f x‖ₑ ^ 2 ∂dx) := by
      rw [lintegral_add_left ((hmd 0).const_mul 2), lintegral_const_mul _ (hmd 0),
        lintegral_const_mul _ (hmd 1), ← mul_add, ← mul_assoc]
      norm_num

/-- `eLpNorm f 2 μ ^ 2 = ∫⁻ ‖f‖ₑ ^ 2 dμ`. -/
lemma eLpNorm_two_sq {E : Type} [NormedAddCommGroup E] (f : Point → E) (μ : Measure Point) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at this
  simpa only [ENNReal.rpow_two] using this

/-- **Weighted Hardy, eLpNorm form.** -/
theorem hardy_ctest_eLpNorm {f : Field ℂ} (hf : CTest f) :
    eLpNorm f 2 μw ≤ 3 * (eLpNorm (partialD 0 f) 2 dx + eLpNorm (partialD 1 f) 2 dx) := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq]
  refine (hardy_ctest hf).trans ?_
  rw [← eLpNorm_two_sq (partialD 0 f) dx, ← eLpNorm_two_sq (partialD 1 f) dx, mul_pow]
  set A := eLpNorm (partialD 0 f) 2 dx
  set B := eLpNorm (partialD 1 f) 2 dx
  have h1 : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by
    rw [add_sq]; exact add_le_add le_self_add le_rfl
  calc 8 * (A ^ 2 + B ^ 2) ≤ 8 * (A + B) ^ 2 := by gcongr
    _ ≤ 3 ^ 2 * (A + B) ^ 2 := by gcongr; norm_num

#print axioms hardy_ctest_eLpNorm
#print axioms lintegral_lt_le

end Karman.Wake.ZDens
