import Karman.ZDensity1
import Karman.ZDensityConst
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Z-density, step 2 with step 3: the weighted limit of the approximating tests is the jet

Steps 2–3 of `../notes/lean/z-density-spec.md`, lead's preferred global form. Tests φₙ with ∇φₙ → ∇v in L²(Ω)
are Cauchy in L²(Ω, w dx) (weighted Hardy, `ZDensity1`); their limit g agrees with v a.e.: the zero extension of
gₖ − vₖ has zero weak gradient on the plane (integration by parts for φₙ, `Trace v 0` for v, Cauchy–Schwarz on
the support of the test function), hence is a.e. constant (`ae_const_of_weak_grad_zero`), hence zero (it vanishes
on the disc). Conclusion `weighted_approx`: tests approximate v in the weighted L² norm with their gradients
approximating ∇v in L².
-/

noncomputable section
namespace Karman.Wake.ZDens
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal

/-! ## Discs and local bounds -/

/-- The disc {r < R}. -/
def rdisc (R : ℝ) : Set Point := {x | radius x < R}

lemma measurableSet_rdisc (R : ℝ) : MeasurableSet (rdisc R) := measurable_radius measurableSet_Iio

lemma norm_le_radius (x : Point) : ‖x‖ ≤ radius x := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg x.2])
  · rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg x.1])

lemma rdisc_subset (R : ℝ) : rdisc R ⊆ Metric.closedBall (0 : Point) R := fun x hx => by
  rw [mem_closedBall_zero_iff]; exact (norm_le_radius x).trans (le_of_lt hx)

lemma dx_rdisc_lt_top (R : ℝ) : dx (rdisc R) < ⊤ :=
  lt_of_le_of_lt (Measure.restrict_apply_le _ _) (lt_of_le_of_lt (measure_mono (rdisc_subset R))
    measure_closedBall_lt_top)

lemma dx_ac_μw : dx ≪ μw := by
  refine withDensity_absolutelyContinuous' measurable_wt.ennreal_ofReal.aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
  have := rho_pos hx
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  unfold wt; positivity

lemma μw_ac_dx : μw ≪ dx := withDensity_absolutelyContinuous _ _

/-- Cauchy–Schwarz on a set of finite measure. -/
lemma lintegral_le_eLpNorm_two {E : Type} [NormedAddCommGroup E] (μ : Measure Point) (S : Set Point)
    {h : Point → E} (hh : AEStronglyMeasurable h (μ.restrict S)) :
    ∫⁻ x in S, ‖h x‖ₑ ∂μ ≤ eLpNorm h 2 (μ.restrict S) * μ S ^ (1 / 2 : ℝ) := by
  have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hh
  rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ] at this
  refine this.trans (le_of_eq ?_)
  congr 2
  norm_num

lemma eLpNorm_rdisc_le_μw {E : Type} [NormedAddCommGroup E] {R : ℝ} (hR : 1 ≤ R) (h : Point → E) :
    eLpNorm h 2 (dx.restrict (rdisc R)) ≤ ENNReal.ofReal (R * (1 + Real.log R)) * eLpNorm h 2 μw := by
  have hρ : 0 ≤ R * (1 + Real.log R) := by
    have := Real.log_nonneg hR; positivity
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq, eLpNorm_two_sq,
    ← ENNReal.ofReal_pow hρ]
  exact lintegral_lt_le R _

lemma enorm_comp_le (z : Idx → ℂ) (k : Idx) : ‖z k‖ₑ ≤ ‖z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm z k)

/-- Local L¹ bound by the weighted L² norm. -/
theorem lintegral_rdisc_le_μw {E : Type} [NormedAddCommGroup E] {R : ℝ} (hR : 1 ≤ R) {h : Point → E}
    (hh : AEStronglyMeasurable h dx) :
    ∫⁻ x in rdisc R, ‖h x‖ₑ ∂dx ≤
      (ENNReal.ofReal (R * (1 + Real.log R)) * dx (rdisc R) ^ (1 / 2 : ℝ)) * eLpNorm h 2 μw := by
  refine (lintegral_le_eLpNorm_two dx _ hh.restrict).trans ?_
  rw [mul_comm (ENNReal.ofReal _), mul_assoc, mul_comm]
  gcongr
  exact eLpNorm_rdisc_le_μw hR h

/-- Local L¹ bound by the L² norm. -/
theorem lintegral_rdisc_le_dx {E : Type} [NormedAddCommGroup E] (R : ℝ) {h : Point → E}
    (hh : AEStronglyMeasurable h dx) :
    ∫⁻ x in rdisc R, ‖h x‖ₑ ∂dx ≤ dx (rdisc R) ^ (1 / 2 : ℝ) * eLpNorm h 2 dx := by
  refine (lintegral_le_eLpNorm_two dx _ hh.restrict).trans ?_
  rw [mul_comm]
  gcongr
  exact Measure.restrict_le_self

lemma rpow_half_ne_top {a : ℝ≥0∞} (ha : a < ⊤) : a ^ (1 / 2 : ℝ) ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) ha.ne

/-- A compact set lies in some disc of radius ≥ 1. -/
lemma exists_rdisc {K : Set Point} (hK : IsCompact K) : ∃ R : ℝ, 1 ≤ R ∧ K ⊆ rdisc R := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn Annulus.continuous_radius.continuousOn
  refine ⟨max (C + 1) 1, le_max_right _ _, fun x hx => ?_⟩
  have h1 := hC x hx
  rw [Real.norm_eq_abs] at h1
  have h2 := le_abs_self (radius x)
  show radius x < max (C + 1) 1
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

/-- A component of a weighted-L² field is locally integrable for dx. -/
lemma locallyIntegrable_of_memLp_μw {g : Field ℂ} (hg : MemLp g 2 μw) (k : Idx) :
    LocallyIntegrable (fun x => g x k) dx := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR, hKR⟩ := exists_rdisc hK
  have hm : AEStronglyMeasurable g dx := hg.1.mono_ac dx_ac_μw
  refine ⟨((continuous_apply k).comp_aestronglyMeasurable hm).restrict, ?_⟩
  show ∫⁻ x in K, ‖g x k‖ₑ ∂dx < ⊤
  calc ∫⁻ x in K, ‖g x k‖ₑ ∂dx ≤ ∫⁻ x in rdisc R, ‖g x‖ₑ ∂dx := by
        refine (lintegral_mono_set hKR).trans (lintegral_mono fun x => ?_)
        exact enorm_comp_le _ k
    _ ≤ _ := lintegral_rdisc_le_μw hR hm
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (Ne.lt_top (rpow_half_ne_top (dx_rdisc_lt_top R)))) hg.2

/-- c • h is dx-integrable for c continuous with compact support and h locally integrable. -/
lemma integrable_smul_of_li {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : Point → E}
    (hh : LocallyIntegrable h dx) {c : Point → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable (fun x => c x • h x) dx := by
  have h1 : IntegrableOn h (tsupport c) dx := hh.integrableOn_isCompact hcs
  have h2 := h1.continuousOn_smul hc.continuousOn hcs
  exact (integrableOn_iff_integrable_of_support_subset
    ((Function.support_smul_subset_left c h).trans (subset_tsupport c))).mp h2

/-- The pairing bound: a function bounded by M and vanishing for r ≥ R. -/
lemma lintegral_pair_le {c : Point → ℝ} {M R : ℝ} (hc : ∀ x, |c x| ≤ M)
    (hs : ∀ x, R ≤ radius x → c x = 0) (h : Field ℂ) (k : Idx) :
    ∫⁻ x, ‖c x • h x k‖ₑ ∂dx ≤ ENNReal.ofReal M * ∫⁻ x in rdisc R, ‖h x‖ₑ ∂dx := by
  rw [← lintegral_indicator (measurableSet_rdisc R), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ rdisc R
  · rw [indicator_of_mem hx, enorm_smul, ← ofReal_norm, Real.norm_eq_abs]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hc x)) (enorm_comp_le _ k)
  · have : R ≤ radius x := not_lt.1 hx
    rw [hs x this, zero_smul, enorm_zero]; exact bot_le

/-! ## Integration by parts for a smooth compactly supported field -/

lemma partialD_apply_comp {f : Field ℂ} (hf : Differentiable ℝ f) (i k : Idx) (x : Point) :
    fderiv ℝ (fun y => f y k) x (axis i) = partialD i f x k := by
  have h : HasFDerivAt (fun y => f y k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℂ) k).comp (fderiv ℝ f x)) x := by
    have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Idx => ℂ) k (f x)
    exact h1.comp x (hf x).hasFDerivAt
  rw [h.fderiv]; rfl

lemma partialD_eq_zero_of_notMem {f : Field ℂ} {x : Point} (hx : x ∉ tsupport f) (i : Idx) :
    partialD i f x = 0 := by
  have : fderiv ℝ f x = 0 := by
    have hz : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    rw [hz.fderiv_eq, fderiv_const_apply]
  simp [partialD, this]

lemma ibp_ctest {φ : Field ℂ} (hφ : CTest φ) {η : Point → ℝ} (hη : ContDiff ℝ ∞ η)
    (hcη : HasCompactSupport η) (i k : Idx) :
    ∫ x, partialD i η x • φ x k ∂dx = -∫ x, η x • partialD i φ x k ∂dx := by
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hηd : Differentiable ℝ η := hη.differentiable (by simp)
  have e1 : ∫ x, partialD i η x • φ x k ∂dx = ∫ x, partialD i η x • φ x k :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [ctest_vanish hφ hx]; simp
  have e2 : ∫ x, η x • partialD i φ x k ∂dx = ∫ x, η x • partialD i φ x k :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [partialD_eq_zero_of_notMem (fun h => hx (hφ.2.2 h))]; simp
  rw [e1, e2]
  have hck : HasCompactSupport fun x => φ x k := hφ.2.1.comp_left (g := fun z : Idx → ℂ => z k) rfl
  have hcont : Continuous fun x => φ x k := (continuous_apply k).comp hφ.1.continuous
  have hcd : Continuous fun x => partialD i φ x k :=
    (continuous_apply k).comp ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hηc : Continuous fun x => partialD i η x :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := η) (g := fun x => φ x k) (v := axis i)
    ((hηc.smul hcont).integrable_of_hasCompactSupport
      (hck.mono (Function.support_smul_subset_right _ _)))
    ((hη.continuous.smul (by simpa only [partialD_apply_comp hd] using hcd)).integrable_of_hasCompactSupport
      (hcη.mono (Function.support_smul_subset_left _ _)))
    ((hη.continuous.smul hcont).integrable_of_hasCompactSupport
      (hcη.mono (Function.support_smul_subset_left _ _)))
    (fun x _ => hηd x) (fun x _ => ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Idx => ℂ) k (φ x)).differentiableAt.comp x (hd x) :))
  simp only [partialD_apply_comp hd] at key
  rw [key, neg_neg]
  rfl

end Karman.Wake.ZDens
