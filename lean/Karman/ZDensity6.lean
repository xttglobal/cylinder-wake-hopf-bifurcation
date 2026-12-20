import Karman.TensorPoincare
import Karman.Wirtinger
import Karman.AnnulusIneq
import Karman.ZDensity4

/-!
# Z-density, step 5: Poincaré on the annulus R ≤ r ≤ 2R with constant 66R²

For s : ℝ² → ℂ of class C¹ and R > 0 there is c ∈ ℂ with
∫_{R≤r≤2R} |s − c|² ≤ 66R² ∫_{R≤r≤2R} (|∂₀s|² + |∂₁s|²).
Route (spec, step 5): polar coordinates (`Annulus.lintegral_polar`) and `Poinc.tensor_poincare` with
`projPoincare_zero` on [R, 2R] × [−π, π]: ∫|S − c|² ≤ (R²/π²)∫|∂_rS|² + 4∫|∂_θS|² for S = s ∘ pol, then
|∂_rS|² ≤ 2G, |∂_θS|² ≤ 2r²G with G = |∂₀s|² + |∂₁s|², and R ≤ r ≤ 2R for the Jacobian.
-/

noncomputable section
namespace Karman.Wake.ZDens
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

/-- The closed annulus R ≤ r ≤ 2R. -/
def Acl (R : ℝ) : Set Point := radius ⁻¹' Icc R (2 * R)

lemma measurableSet_Acl (R : ℝ) : MeasurableSet (Acl R) :=
  Annulus.continuous_radius.measurable measurableSet_Icc

/-- Polar coordinates on a radial set away from the origin. -/
lemma lintegral_radial {I : Set ℝ} (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0) (g : Point → ℝ≥0∞) :
    ∫⁻ x in radius ⁻¹' I, g x =
      ∫⁻ p in I ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * g (Annulus.pol p.1 p.2) := by
  rw [← lintegral_indicator (Annulus.continuous_radius.measurable hI), Annulus.lintegral_polar]
  have hsub : I ×ˢ Ioo (-π) π ⊆ polarCoord.target := fun p hp => ⟨hI0 hp.1, hp.2⟩
  have hPt : I ×ˢ Ioo (-π) π ∩ polarCoord.target = I ×ˢ Ioo (-π) π := inter_eq_left.2 hsub
  rw [← hPt, ← setLIntegral_indicator (hI.prod measurableSet_Ioo)]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
  have hr : 0 < p.1 := hp.1
  have hrad := Annulus.radius_pol hr.le p.2
  by_cases h : p ∈ I ×ˢ Ioo (-π) π
  · have ha : Annulus.pol p.1 p.2 ∈ radius ⁻¹' I := by
      show radius (Annulus.pol p.1 p.2) ∈ I
      rw [hrad]; exact h.1
    rw [indicator_of_mem h, indicator_of_mem ha]
  · have ha : Annulus.pol p.1 p.2 ∉ radius ⁻¹' I := by
      intro ha
      have h' : radius (Annulus.pol p.1 p.2) ∈ I := ha
      rw [hrad] at h'
      exact h ⟨h', hp.2⟩
    rw [indicator_of_notMem h, indicator_of_notMem ha, mul_zero]

lemma hasFDerivAt_pol (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => Annulus.pol q.1 q.2)
      (((p.1 • ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (p.1 • (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h1 := hfst.mul ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hsnd)
  have h2 := hfst.mul ((Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hsnd)
  exact h1.prodMk h2

/-- The directional derivatives of s ∘ pol. -/
lemma fderiv_comp_pol {s : Point → ℂ} (hs : Differentiable ℝ s) (p : ℝ × ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => s (Annulus.pol q.1 q.2)) p v =
      ((Real.cos p.2 * v.1 - p.1 * Real.sin p.2 * v.2 : ℝ) : ℂ) * partialD 0 s (Annulus.pol p.1 p.2) +
      ((Real.sin p.2 * v.1 + p.1 * Real.cos p.2 * v.2 : ℝ) : ℂ) * partialD 1 s (Annulus.pol p.1 p.2) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => s (Annulus.pol q.1 q.2)) _ p :=
    (hs (Annulus.pol p.1 p.2)).hasFDerivAt.comp p (hasFDerivAt_pol p)
  rw [h.fderiv, ContinuousLinearMap.comp_apply, clm_pointC]
  unfold partialD
  congr 2 <;> simp <;> ring

lemma norm_fderiv_pol_le {s : Point → ℂ} (hs : Differentiable ℝ s) (p : ℝ × ℝ) (v : ℝ × ℝ)
    (h1 : |Real.cos p.2 * v.1 - p.1 * Real.sin p.2 * v.2| ≤ M)
    (h2 : |Real.sin p.2 * v.1 + p.1 * Real.cos p.2 * v.2| ≤ M) :
    ‖fderiv ℝ (fun q : ℝ × ℝ => s (Annulus.pol q.1 q.2)) p v‖ ^ 2 ≤
      2 * M ^ 2 * (‖partialD 0 s (Annulus.pol p.1 p.2)‖ ^ 2 + ‖partialD 1 s (Annulus.pol p.1 p.2)‖ ^ 2) := by
  rw [fderiv_comp_pol hs]
  set A := ‖partialD 0 s (Annulus.pol p.1 p.2)‖
  set B := ‖partialD 1 s (Annulus.pol p.1 p.2)‖
  have hM : 0 ≤ M := (abs_nonneg _).trans h1
  have hle : ‖((Real.cos p.2 * v.1 - p.1 * Real.sin p.2 * v.2 : ℝ) : ℂ) * partialD 0 s (Annulus.pol p.1 p.2) +
      ((Real.sin p.2 * v.1 + p.1 * Real.cos p.2 * v.2 : ℝ) : ℂ) * partialD 1 s (Annulus.pol p.1 p.2)‖ ≤
      M * A + M * B := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  calc _ ≤ (M * A + M * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ 2 * M ^ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B), mul_nonneg hM hM]


/-- **Annulus Poincaré.** -/
theorem poincare_Acl {s : Point → ℂ} (hs : ContDiff ℝ 1 s) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℂ, ∫⁻ x in Acl R, ‖s x - c‖ₑ ^ 2 ≤
      ENNReal.ofReal (66 * R ^ 2) * ∫⁻ x in Acl R, (‖partialD 0 s x‖ₑ ^ 2 + ‖partialD 1 s x‖ₑ ^ 2) := by
  have hd : Differentiable ℝ s := hs.differentiable one_ne_zero
  have hpc : Continuous fun p : ℝ × ℝ => Annulus.pol p.1 p.2 := Annulus.continuous_pol
  set S : ℝ × ℝ → ℂ := fun q => s (Annulus.pol q.1 q.2) with hS
  have hSc : ContDiff ℝ 1 S := hs.comp (by unfold Annulus.pol; fun_prop)
  have hlip : ∃ K, LipschitzOnWith K S (Icc R (R + R) ×ˢ Icc (-π) (-π + 2 * π)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hSc.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨C.toNNReal, Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (hSc.differentiable one_ne_zero) x) (fun x hx => ?_)
      ((convex_Icc _ _).prod (convex_Icc _ _))⟩
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact le_max_of_le_left (hC x hx)
  have hπ : 0 < π ^ 2 := by positivity
  obtain ⟨P, hP, -, hineq⟩ := Poinc.tensor_poincare Poinc.projPoincare_zero Poinc.projPoincare_zero
    hπ hπ hR (by positivity : (0 : ℝ) < 2 * π) S hlip
  obtain ⟨cc, hcc⟩ := hP
  have hPc : ∀ z, P z = cc 0 0 := fun z => by rw [hcc z]; simp
  refine ⟨cc 0 0, ?_⟩
  simp only [hPc] at hineq
  rw [show R + R = 2 * R by ring, show -π + 2 * π = π by ring] at hineq
  set c := cc 0 0
  set Q : Set (ℝ × ℝ) := Icc R (2 * R) ×ˢ Icc (-π) π with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  set G : Point → ℝ := fun y => ‖partialD 0 s y‖ ^ 2 + ‖partialD 1 s y‖ ^ 2 with hG
  have hpd : ∀ i : Idx, Continuous (partialD i s) := fun i =>
    (hs.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hGc : Continuous fun z : ℝ × ℝ => G (Annulus.pol z.1 z.2) :=
    (((hpd 0).norm.pow 2).add ((hpd 1).norm.pow 2)).comp hpc
  have hG0 : ∀ y, 0 ≤ G y := fun y => by positivity
  have hI : ∀ F : ℝ × ℝ → ℝ, Continuous F → IntegrableOn F Q := fun F hF =>
    hF.continuousOn.integrableOn_compact hQc
  have hdS : ∀ v : ℝ × ℝ, Continuous fun z => ‖fderiv ℝ S z v‖ ^ 2 := fun v =>
    ((hSc.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2
  -- pointwise bounds on Q
  have b1 : ∀ z ∈ Q, ‖fderiv ℝ S z (1, 0)‖ ^ 2 ≤ 2 * G (Annulus.pol z.1 z.2) := fun z _ => by
    have := norm_fderiv_pol_le (M := 1) hd z (1, 0)
      (by simpa using Real.abs_cos_le_one z.2) (by simpa using Real.abs_sin_le_one z.2)
    simp only [hG]
    simpa using this
  have b2 : ∀ z ∈ Q, ‖fderiv ℝ S z (0, 1)‖ ^ 2 ≤ 8 * R ^ 2 * G (Annulus.pol z.1 z.2) := fun z hz => by
    have hz1 : R ≤ z.1 := hz.1.1
    have hz2 : z.1 ≤ 2 * R := hz.1.2
    have hz0 : 0 ≤ z.1 := hR.le.trans hz1
    have k1 : |Real.cos z.2 * 0 - z.1 * Real.sin z.2 * 1| ≤ 2 * R := by
      rw [show Real.cos z.2 * 0 - z.1 * Real.sin z.2 * 1 = -(z.1 * Real.sin z.2) by ring, abs_neg,
        abs_mul, abs_of_nonneg hz0]
      exact (mul_le_of_le_one_right hz0 (Real.abs_sin_le_one _)).trans hz2
    have k2 : |Real.sin z.2 * 0 + z.1 * Real.cos z.2 * 1| ≤ 2 * R := by
      rw [show Real.sin z.2 * 0 + z.1 * Real.cos z.2 * 1 = z.1 * Real.cos z.2 by ring,
        abs_mul, abs_of_nonneg hz0]
      exact (mul_le_of_le_one_right hz0 (Real.abs_cos_le_one _)).trans hz2
    have := norm_fderiv_pol_le hd z (0, 1) k1 k2
    simp only [hG]
    linarith
  have i1 : ∫ z in Q, ‖fderiv ℝ S z (1, 0)‖ ^ 2 ≤ ∫ z in Q, 2 * G (Annulus.pol z.1 z.2) :=
    setIntegral_mono_on (hI _ (hdS _)) (hI _ (continuous_const.mul hGc)) hQm b1
  have i2 : ∫ z in Q, ‖fderiv ℝ S z (0, 1)‖ ^ 2 ≤ ∫ z in Q, 8 * R ^ 2 * G (Annulus.pol z.1 z.2) :=
    setIntegral_mono_on (hI _ (hdS _)) (hI _ (continuous_const.mul hGc)) hQm b2
  have i3 : ∫ z in Q, G (Annulus.pol z.1 z.2) ≤ ∫ z in Q, R⁻¹ * (z.1 * G (Annulus.pol z.1 z.2)) := by
    refine setIntegral_mono_on (hI _ hGc) (hI _ (continuous_const.mul (continuous_fst.mul hGc))) hQm
      fun z hz => ?_
    rw [← mul_assoc, ← div_eq_inv_mul]
    have : 1 ≤ z.1 / R := by rw [le_div_iff₀ hR, one_mul]; exact hz.1.1
    nlinarith [hG0 (Annulus.pol z.1 z.2)]
  set IG := ∫ z in Q, G (Annulus.pol z.1 z.2)
  set IrG := ∫ z in Q, z.1 * G (Annulus.pol z.1 z.2)
  have hIG0 : 0 ≤ IG := setIntegral_nonneg hQm fun z _ => hG0 _
  rw [integral_const_mul] at i1 i2
  rw [integral_const_mul] at i3
  have hpi2 : 2 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hreal : ∫ z in Q, ‖S z - c‖ ^ 2 ≤ 33 * R * IrG := by
    have e4 : (2 * π) ^ 2 / π ^ 2 = 4 := by field_simp; ring
    rw [e4] at hineq
    have t1 : R ^ 2 / π ^ 2 * (∫ z in Q, ‖fderiv ℝ S z (1, 0)‖ ^ 2) ≤ R ^ 2 * IG := by
      calc _ ≤ R ^ 2 / π ^ 2 * (2 * IG) := mul_le_mul_of_nonneg_left i1 (by positivity)
        _ = R ^ 2 * (2 / π ^ 2) * IG := by ring
        _ ≤ R ^ 2 * 1 * IG := by
          gcongr
          rw [div_le_one hπ]; exact hpi2
        _ = R ^ 2 * IG := by ring
    have t2 : 33 * R ^ 2 * IG ≤ 33 * R * IrG := by
      calc 33 * R ^ 2 * IG ≤ 33 * R ^ 2 * (R⁻¹ * IrG) := by gcongr
        _ = 33 * R * IrG * (R * R⁻¹) := by ring
        _ = 33 * R * IrG := by rw [mul_inv_cancel₀ hR.ne', mul_one]
    linarith
  -- back to the annulus
  have hsub : Icc R (2 * R) ⊆ Ioi 0 := fun r hr => lt_of_lt_of_le hR hr.1
  have hrestr : (volume.restrict (Icc R (2 * R) ×ˢ Ioo (-π) π) : Measure (ℝ × ℝ)) = volume.restrict Q := by
    rw [hQ, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hL : ∫⁻ x in Acl R, ‖s x - c‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * R) * ENNReal.ofReal (∫ z in Q, ‖S z - c‖ ^ 2) := by
    rw [Acl, lintegral_radial measurableSet_Icc hsub, hrestr,
      ofReal_integral_eq_lintegral_ofReal (hI (fun z => ‖S z - c‖ ^ 2)
        ((hSc.continuous.sub continuous_const).norm.pow 2)) (ae_of_all _ fun _ => sq_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hQm fun z hz => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hz.1.2) le_rfl
  have hRr : ∫⁻ x in Acl R, (‖partialD 0 s x‖ₑ ^ 2 + ‖partialD 1 s x‖ₑ ^ 2) = ENNReal.ofReal IrG := by
    rw [Acl, lintegral_radial measurableSet_Icc hsub, hrestr,
      ofReal_integral_eq_lintegral_ofReal (hI (fun z => z.1 * G (Annulus.pol z.1 z.2)) (continuous_fst.mul hGc))
        (ae_restrict_of_forall_mem hQm fun z hz => mul_nonneg (hR.le.trans hz.1.1) (hG0 _))]
    refine setLIntegral_congr_fun hQm fun z hz => ?_
    simp only [hG]
    rw [ENNReal.ofReal_mul (hR.le.trans hz.1.1), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [hRr]
  refine hL.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hIrG : 0 ≤ IrG := setIntegral_nonneg hQm fun z hz => mul_nonneg (hR.le.trans hz.1.1) (hG0 _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2 * R * ∫ z in Q, ‖S z - c‖ ^ 2 ≤ 2 * R * (33 * R * IrG) := by gcongr
    _ = 66 * R ^ 2 * IrG := by ring

#print axioms poincare_Acl

end Karman.Wake.ZDens
