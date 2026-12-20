import Karman.Statement
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Two inequalities on the annulus D = {1 < |x| < R} for fields vanishing on the unit circle

For φ : ℝ² → ℝ² Lipschitz with φ = 0 on |x| = 1, write |φ|² = Σ_k φ_k² (`normSq`) and
|∇φ|² = Σ_i Σ_k (∂_i φ_k)² (`gradSq`, a.e. gradient by Rademacher).

* `weighted_l2` (T_D): for m measurable with |m x| ≤ F(|x|) on D,
  ∫_D |φ|² m² ≤ (∫_D |∇φ|²) · ∫_{(1,R)} r log r F(r)² dr.
* `c4_inequality` (C₄ with R = 1600): ∫_D (|φ|²)² ≤ 66.5⁴ (∫_D |∇φ|²)².

Route (polar coordinates, `lintegral_comp_polarCoord_symm`):
1. radial step: |φ(r,θ)|² ≤ log r · ∫_1^R s |∂_s φ(s,θ)|² ds (FTC along the ray, Hölder);
2. circle step: |φ(r,θ)|² ≤ (1/2π) ∫ |φ(r,·)|² + ∫ |φ| |∂_θ φ| (FTC both ways round the circle);
3. multiply the two bounds (one depends on θ only, the other on r only) and integrate (Tonelli);
   ∫∫ r² |φ| |∇_θ φ| is bounded by AM–GM with a fixed weight; E_r + E_θ = ∫_D |∇φ|².
-/

noncomputable section
namespace Karman.Wake
namespace Annulus
open MeasureTheory Set Filter Real
open scoped Topology NNReal ENNReal Interval

/-! ## Definitions -/

/-- The annulus D = {1 < |x| < R}. -/
def annulus (R : ℝ) : Set Point := {x | 1 < radius x ∧ radius x < R}

/-- |φ x|² = Σ_k (φ x k)². -/
def normSq (φ : Point → Idx → ℝ) (x : Point) : ℝ := ∑ k, φ x k ^ 2

/-- |∇φ x|² = Σ_i Σ_k (∂_i φ_k x)². -/
def gradSq (φ : Point → Idx → ℝ) (x : Point) : ℝ := ∑ i, ∑ k, partialD i φ x k ^ 2

/-- The polar map (r, θ) ↦ (r cos θ, r sin θ). -/
def pol (r θ : ℝ) : Point := (r * cos θ, r * sin θ)

/-- Squared radial derivative at (r, θ). -/
def Dr (φ : Point → Idx → ℝ) (r θ : ℝ) : ℝ :=
  ∑ k, (cos θ * partialD 0 φ (pol r θ) k + sin θ * partialD 1 φ (pol r θ) k) ^ 2

/-- Squared angular derivative divided by r², at (r, θ). -/
def Dt (φ : Point → Idx → ℝ) (r θ : ℝ) : ℝ :=
  ∑ k, (-sin θ * partialD 0 φ (pol r θ) k + cos θ * partialD 1 φ (pol r θ) k) ^ 2

/-- The polar rectangle of the annulus. -/
def P (R : ℝ) : Set (ℝ × ℝ) := Ioo 1 R ×ˢ Ioo (-π) π

/-- The Euclidean norm on ℝ², as a map to `EuclideanSpace`. -/
def eL : (Idx → ℝ) →L[ℝ] EuclideanSpace ℝ Idx :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx => ℝ)).symm.toContinuousLinearMap

/-- |φ x| (Euclidean). -/
def nrm (φ : Point → Idx → ℝ) (x : Point) : ℝ := ‖eL (φ x)‖

/-- The radial energy along the ray at angle θ. -/
def Q (φ : Point → Idx → ℝ) (R θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioo 1 R, ENNReal.ofReal (s * Dr φ s θ)

/-- Radial energy E_r. -/
def Er (φ : Point → Idx → ℝ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in P R, ENNReal.ofReal (p.1 * Dr φ p.1 p.2)

/-- Angular energy E_θ. -/
def Et (φ : Point → Idx → ℝ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in P R, ENNReal.ofReal (p.1 * Dt φ p.1 p.2)

/-- ∫ |φ(r,·)|² over the circle. -/
def Acirc (φ : Point → Idx → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (normSq φ (pol r θ))

/-- ∫ |φ(r,·)| · r |∇_θ φ| over the circle. -/
def Pcirc (φ : Point → Idx → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (nrm φ (pol r θ) * (r * √(Dt φ r θ)))

variable {φ : Point → Idx → ℝ} {K : ℝ≥0}

/-! ## Elementary facts -/

lemma radius_pol {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : radius (pol r θ) = r := by
  unfold radius pol
  have : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  rw [this, Real.sqrt_sq hr]

lemma continuous_radius : Continuous radius := by
  unfold radius; fun_prop

lemma measurableSet_annulus (R : ℝ) : MeasurableSet (annulus R) :=
  continuous_radius.measurable measurableSet_Ioo

lemma measurableSet_P (R : ℝ) : MeasurableSet (P R) :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma continuous_pol : Continuous (fun p : ℝ × ℝ => pol p.1 p.2) := by
  unfold pol; fun_prop

lemma polarCoord_symm_eq (p : ℝ × ℝ) : polarCoord.symm p = pol p.1 p.2 := by
  simp [pol]

lemma P_subset_target (R : ℝ) : P R ⊆ polarCoord.target := by
  rintro ⟨r, θ⟩ ⟨hr, hθ⟩
  exact ⟨lt_trans one_pos hr.1, hθ⟩

lemma restrict_P (R : ℝ) : (volume.restrict (P R) : Measure (ℝ × ℝ)) =
    (volume.restrict (Ioo 1 R)).prod (volume.restrict (Ioo (-π) π)) := by
  rw [Measure.prod_restrict, P]; rfl

lemma gradSq_pol (r θ : ℝ) : gradSq φ (pol r θ) = Dr φ r θ + Dt φ r θ := by
  simp only [gradSq, Dr, Dt, Fin.sum_univ_two]
  linear_combination (-(partialD 0 φ (pol r θ) 0 ^ 2 + partialD 0 φ (pol r θ) 1 ^ 2 +
    partialD 1 φ (pol r θ) 0 ^ 2 + partialD 1 φ (pol r θ) 1 ^ 2)) * sin_sq_add_cos_sq θ

lemma normSq_nonneg (x : Point) : 0 ≤ normSq φ x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma Dr_nonneg (r θ : ℝ) : 0 ≤ Dr φ r θ := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma Dt_nonneg (r θ : ℝ) : 0 ≤ Dt φ r θ := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma eL_norm_sq (v : Idx → ℝ) : ‖eL v‖ ^ 2 = ∑ k, v k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [eL]

lemma nrm_sq (x : Point) : nrm φ x ^ 2 = normSq φ x := eL_norm_sq _

lemma nrm_nonneg (x : Point) : 0 ≤ nrm φ x := norm_nonneg _

lemma nrm_lip (hφ : LipschitzWith K φ) : LipschitzWith (1 * (‖eL‖₊ * K)) (nrm φ) :=
  lipschitzWith_one_norm.comp (eL.lipschitz.comp hφ)

lemma lip_ray (θ : ℝ) : LipschitzWith 1 (fun s : ℝ => pol s θ) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [pol, Prod.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  refine max_le ?_ ?_
  · rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)
  · rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ)

lemma lip_arc (r : ℝ) : LipschitzWith ‖r‖₊ (fun θ : ℝ => pol r θ) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [pol, Prod.dist_eq, Real.dist_eq, coe_nnnorm, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le a b) (abs_nonneg _)
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le a b) (abs_nonneg _)

lemma fderiv_apply_pair (x : Point) (c s : ℝ) (k : Idx) :
    fderiv ℝ φ x (c, s) k = c * partialD 0 φ x k + s * partialD 1 φ x k := by
  have : ((c, s) : Point) = c • axis 0 + s • axis 1 := by simp [axis]
  rw [this, map_add, map_smul, map_smul]
  simp [partialD]

lemma measurable_partialD_pol (i k : Idx) :
    Measurable (fun p : ℝ × ℝ => partialD i φ (pol p.1 p.2) k) := by
  have h1 : Measurable (fun x : Point => fderiv ℝ φ x (axis i)) :=
    measurable_fderiv_apply_const ℝ φ (axis i)
  exact (measurable_pi_apply k).comp (h1.comp continuous_pol.measurable)

lemma measurable_Dr : Measurable (fun p : ℝ × ℝ => Dr φ p.1 p.2) := by
  unfold Dr
  refine Finset.measurable_sum _ fun k _ => ?_
  have h0 := measurable_partialD_pol (φ := φ) 0 k
  have h1 := measurable_partialD_pol (φ := φ) 1 k
  fun_prop

lemma measurable_Dt : Measurable (fun p : ℝ × ℝ => Dt φ p.1 p.2) := by
  unfold Dt
  refine Finset.measurable_sum _ fun k _ => ?_
  have h0 := measurable_partialD_pol (φ := φ) 0 k
  have h1 := measurable_partialD_pol (φ := φ) 1 k
  fun_prop

/-! ## Derivative of |φ| along a curve -/

lemma abs_le_of_slopes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → ℝ}
    {w : ℝ → E} {t a : ℝ} {v : E} (hg : HasDerivAt g a t) (hw : HasDerivAt w v t)
    (hle : ∀ s, |g s - g t| ≤ ‖w s - w t‖) : |a| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  refine le_of_tendsto_of_tendsto' hg.tendsto_slope_zero.norm hw.tendsto_slope_zero.norm
    fun h => ?_
  simp only [norm_smul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hle (t + h))
    (norm_nonneg _)

/-- (d/dt |φ(γ t)|)² ≤ |Dφ(γ t) γ'(t)|² where φ is differentiable at γ t. -/
lemma deriv_nrm_comp_sq_le {γ : ℝ → Point} {v : Point} {t : ℝ} (hγ : HasDerivAt γ v t)
    (hφ : DifferentiableAt ℝ φ (γ t)) :
    deriv (fun s => nrm φ (γ s)) t ^ 2 ≤ ∑ k, fderiv ℝ φ (γ t) v k ^ 2 := by
  by_cases hd : DifferentiableAt ℝ (fun s => nrm φ (γ s)) t
  · have hw : HasDerivAt (fun s => eL (φ (γ s))) (eL (fderiv ℝ φ (γ t) v)) t :=
      (eL.hasFDerivAt.comp (γ t) hφ.hasFDerivAt).comp_hasDerivAt t hγ
    have hle := abs_le_of_slopes hd.hasDerivAt hw (fun s => abs_norm_sub_norm_le _ _)
    have := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rwa [sq_abs, eL_norm_sq] at this
  · rw [deriv_zero_of_not_differentiableAt hd]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma deriv_ray_sq_le {s θ : ℝ} (hφ : DifferentiableAt ℝ φ (pol s θ)) :
    deriv (fun t => nrm φ (pol t θ)) s ^ 2 ≤ Dr φ s θ := by
  have hγ : HasDerivAt (fun t => pol t θ) (cos θ, sin θ) s :=
    (hasDerivAt_mul_const (cos θ)).prodMk (hasDerivAt_mul_const (sin θ))
  have := deriv_nrm_comp_sq_le hγ hφ
  simpa only [fderiv_apply_pair, Dr] using this

lemma deriv_arc_sq_le {r θ : ℝ} (hφ : DifferentiableAt ℝ φ (pol r θ)) :
    deriv (fun t => nrm φ (pol r t)) θ ^ 2 ≤ r ^ 2 * Dt φ r θ := by
  have hγ : HasDerivAt (fun t => pol r t) (r * -sin θ, r * cos θ) θ :=
    ((hasDerivAt_cos θ).const_mul r).prodMk ((hasDerivAt_sin θ).const_mul r)
  have := deriv_nrm_comp_sq_le hγ hφ
  refine this.trans (le_of_eq ?_)
  simp only [fderiv_apply_pair, Dt, Fin.sum_univ_two]
  ring

/-! ## Polar coordinates and a.e. differentiability -/

lemma lintegral_polar (f : Point → ℝ≥0∞) :
    ∫⁻ x, f x = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * f (pol p.1 p.2) := by
  rw [← lintegral_comp_polarCoord_symm]
  simp only [polarCoord_symm_eq, smul_eq_mul]

lemma lintegral_annulus (R : ℝ) (g : Point → ℝ≥0∞) :
    ∫⁻ x in annulus R, g x = ∫⁻ p in P R, ENNReal.ofReal p.1 * g (pol p.1 p.2) := by
  rw [← lintegral_indicator (measurableSet_annulus R), lintegral_polar]
  have hPt : P R ∩ polarCoord.target = P R := inter_eq_left.2 (P_subset_target R)
  rw [← hPt, ← setLIntegral_indicator (measurableSet_P R)]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
  have hr : 0 < p.1 := hp.1
  have hrad := radius_pol hr.le p.2
  by_cases h : p ∈ P R
  · have ha : pol p.1 p.2 ∈ annulus R := by
      show 1 < radius (pol p.1 p.2) ∧ radius (pol p.1 p.2) < R
      rw [hrad]; exact h.1
    rw [indicator_of_mem h, indicator_of_mem ha]
  · have ha : pol p.1 p.2 ∉ annulus R := by
      intro ha
      have ha' : 1 < radius (pol p.1 p.2) ∧ radius (pol p.1 p.2) < R := ha
      rw [hrad] at ha'
      exact h ⟨ha', hp.2⟩
    rw [indicator_of_notMem h, indicator_of_notMem ha, mul_zero]

lemma ae_polar_diff (hφ : LipschitzWith K φ) :
    ∃ N : Set Point, MeasurableSet N ∧ (∀ x, x ∉ N → DifferentiableAt ℝ φ x) ∧
      ∀ᵐ p : ℝ × ℝ, p ∈ polarCoord.target → pol p.1 p.2 ∉ N := by
  set N := toMeasurable volume {x : Point | ¬ DifferentiableAt ℝ φ x}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 hφ.ae_differentiableAt
  refine ⟨N, hNm, fun x hx => ?_, ?_⟩
  · by_contra h; exact hx (subset_toMeasurable _ _ h)
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * N.indicator 1 (pol p.1 p.2)) :=
    measurable_fst.ennreal_ofReal.mul
      ((measurable_one.indicator hNm).comp continuous_pol.measurable)
  have h1 : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * N.indicator 1 (pol p.1 p.2) = 0 := by
    rw [← lintegral_polar, lintegral_indicator_one hNm, hN0]
  rw [lintegral_eq_zero_iff hmeas, EventuallyEq,
    ae_restrict_iff' polarCoord.open_target.measurableSet] at h1
  filter_upwards [h1] with p hp hpt hpN
  have h0 : ENNReal.ofReal p.1 * N.indicator 1 (pol p.1 p.2) = 0 := hp hpt
  have hr : 0 < p.1 := hpt.1
  rw [indicator_of_mem hpN] at h0
  simp only [Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at h0
  exact absurd h0 (not_le.2 hr)

lemma ae_arc (hφ : LipschitzWith K φ) :
    ∀ᵐ r : ℝ, 0 < r → ∀ᵐ θ : ℝ, θ ∈ Ioo (-π) π → DifferentiableAt ℝ φ (pol r θ) := by
  obtain ⟨N, -, hN, h⟩ := ae_polar_diff hφ
  rw [Measure.volume_eq_prod] at h
  have h' := Measure.ae_ae_of_ae_prod h
  filter_upwards [h'] with r hr hr0
  filter_upwards [hr] with θ hθ hθI
  exact hN _ (hθ ⟨hr0, hθI⟩)

lemma ae_ray (hφ : LipschitzWith K φ) :
    ∀ᵐ θ : ℝ, θ ∈ Ioo (-π) π → ∀ᵐ s : ℝ, 0 < s → DifferentiableAt ℝ φ (pol s θ) := by
  obtain ⟨N, hNm, hN, h⟩ := ae_polar_diff hφ
  rw [Measure.volume_eq_prod] at h
  have hm : MeasurableSet {x : ℝ × ℝ | (x.1, x.2) ∈ polarCoord.target → pol x.1 x.2 ∉ N} := by
    have : {x : ℝ × ℝ | (x.1, x.2) ∈ polarCoord.target → pol x.1 x.2 ∉ N} =
        polarCoord.targetᶜ ∪ (fun x : ℝ × ℝ => pol x.1 x.2) ⁻¹' Nᶜ := by
      ext x; simp only [Prod.mk.eta, mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage]; tauto
    rw [this]
    exact polarCoord.open_target.measurableSet.compl.union (continuous_pol.measurable hNm.compl)
  have h' := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (p := fun s θ => (s, θ) ∈ polarCoord.target → pol s θ ∉ N) hm).1
    (Measure.ae_ae_of_ae_prod h)
  filter_upwards [h'] with θ hθ hθI
  filter_upwards [hθ] with s hs hs0
  exact hN _ (hs ⟨hs0, hθI⟩)

/-! ## The radial step -/

lemma lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at H
  have e : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ a, f a * g a ∂μ) ^ 2
      ≤ ((∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by rw [mul_pow, e, e]

lemma lintegral_inv_Ioc {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ s in Ioc 1 r, ENNReal.ofReal s⁻¹ = ENNReal.ofReal (log r) := by
  have hint : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 1 r := by
    refine intervalIntegral.intervalIntegrable_inv (fun x hx => ?_) continuousOn_id
    rw [uIcc_of_le hr] at hx
    exact (lt_of_lt_of_le one_pos hx.1).ne'
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 1 r)] fun s : ℝ => s⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact inv_nonneg.2 (by linarith [hs.1])
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, ← intervalIntegral.integral_of_le hr,
    integral_inv_of_pos one_pos (by linarith), div_one]

lemma ray_ftc (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0) {θ r : ℝ}
    (hr1 : 1 ≤ r) :
    ENNReal.ofReal (nrm φ (pol r θ)) ≤
      ∫⁻ s in Ioc 1 r, ENNReal.ofReal |deriv (fun s => nrm φ (pol s θ)) s| := by
  have hg : LipschitzWith _ (fun s => nrm φ (pol s θ)) := (nrm_lip hφ).comp (lip_ray θ)
  have hac : AbsolutelyContinuousOnInterval (fun s => nrm φ (pol s θ)) 1 r :=
    (hg.lipschitzOnWith (s := uIcc 1 r)).absolutelyContinuousOnInterval
  have hg1 : nrm φ (pol 1 θ) = 0 := by
    rw [nrm, h1 _ (radius_pol zero_le_one θ), map_zero, norm_zero]
  have hftc : ∫ s in (1 : ℝ)..r, deriv (fun s => nrm φ (pol s θ)) s =
      nrm φ (pol r θ) - nrm φ (pol 1 θ) := hac.integral_deriv_eq_sub
  have h := intervalIntegral.abs_integral_le_integral_abs
    (f := deriv (fun s => nrm φ (pol s θ))) (μ := volume) hr1
  rw [hftc, hg1, sub_zero, intervalIntegral.integral_of_le hr1] at h
  have hint : IntegrableOn (fun s => |deriv (fun s => nrm φ (pol s θ)) s|) (Ioc 1 r) :=
    hac.intervalIntegrable_deriv.abs.1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h)

lemma ray_deriv_ae {θ r : ℝ} (hd : ∀ᵐ s : ℝ, 0 < s → DifferentiableAt ℝ φ (pol s θ)) :
    ∀ᵐ s ∂(volume.restrict (Ioc 1 r)),
      ENNReal.ofReal |deriv (fun s => nrm φ (pol s θ)) s| ≤
        ENNReal.ofReal (√(s⁻¹)) * ENNReal.ofReal (√(s * Dr φ s θ)) := by
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioc] with s hs hsI
  have hs0 : 0 < s := lt_trans one_pos hsI.1
  have hD : deriv (fun t => nrm φ (pol t θ)) s ^ 2 ≤ Dr φ s θ := deriv_ray_sq_le (hs hs0)
  have e : √(s⁻¹) * √(s * Dr φ s θ) = √(Dr φ s θ) := by
    rw [← Real.sqrt_mul (inv_nonneg.2 hs0.le), ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), e]
  exact ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt hD)

lemma esq (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal (√x) ^ 2 = ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hx]

lemma ray_holder {θ r : ℝ} (hr1 : 1 ≤ r) :
    (∫⁻ s in Ioc 1 r, ENNReal.ofReal (√(s⁻¹)) * ENNReal.ofReal (√(s * Dr φ s θ))) ^ 2 ≤
      ENNReal.ofReal (log r) * ∫⁻ s in Ioc 1 r, ENNReal.ofReal (s * Dr φ s θ) := by
  have hDm : Measurable (fun s : ℝ => Dr φ s θ) := by
    have h : (fun s : ℝ => Dr φ s θ) = (fun p : ℝ × ℝ => Dr φ p.1 p.2) ∘ (fun s : ℝ => (s, θ)) :=
      rfl
    rw [h]
    exact (measurable_Dr (φ := φ)).comp measurable_prodMk_right
  have hm1 : Measurable (fun s : ℝ => ENNReal.ofReal (√(s⁻¹))) := by fun_prop
  have hm2 : Measurable (fun s : ℝ => ENNReal.ofReal (√(s * Dr φ s θ))) := by fun_prop
  have hH := lintegral_mul_sq_le (μ := volume.restrict (Ioc 1 r)) hm1.aemeasurable hm2.aemeasurable
  have e1 : ∫⁻ s in Ioc 1 r, ENNReal.ofReal (√(s⁻¹)) ^ 2 = ENNReal.ofReal (log r) := by
    rw [← lintegral_inv_Ioc hr1]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs =>
      esq _ (inv_nonneg.2 (by linarith [hs.1]))
  have e2 : ∫⁻ s in Ioc 1 r, ENNReal.ofReal (√(s * Dr φ s θ)) ^ 2 =
      ∫⁻ s in Ioc 1 r, ENNReal.ofReal (s * Dr φ s θ) :=
    setLIntegral_congr_fun measurableSet_Ioc fun s hs =>
      esq _ (mul_nonneg (by linarith [hs.1]) (Dr_nonneg _ _))
  rw [e1, e2] at hH
  exact hH

/-- **Radial step.** On a ray where φ is differentiable a.e., φ(1, θ) = 0 gives
|φ(r,θ)|² ≤ log r · ∫_1^R s |∂_s φ(s,θ)|² ds. -/
lemma radial_bound (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0) {R θ r : ℝ}
    (hr : r ∈ Ioo 1 R) (hd : ∀ᵐ s : ℝ, 0 < s → DifferentiableAt ℝ φ (pol s θ)) :
    ENNReal.ofReal (normSq φ (pol r θ)) ≤ ENNReal.ofReal (log r) * Q φ R θ := by
  have hr1 : (1 : ℝ) ≤ r := hr.1.le
  have hA : ENNReal.ofReal (nrm φ (pol r θ)) ≤
      ∫⁻ s in Ioc 1 r, ENNReal.ofReal (√(s⁻¹)) * ENNReal.ofReal (√(s * Dr φ s θ)) :=
    (ray_ftc hφ h1 hr1).trans (lintegral_mono_ae (ray_deriv_ae hd))
  have hB : ∫⁻ s in Ioc 1 r, ENNReal.ofReal (s * Dr φ s θ) ≤ Q φ R θ :=
    lintegral_mono_set (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩)
  have hsq : ENNReal.ofReal (normSq φ (pol r θ)) = ENNReal.ofReal (nrm φ (pol r θ)) ^ 2 := by
    rw [← ENNReal.ofReal_pow (nrm_nonneg _), nrm_sq]
  rw [hsq]
  calc ENNReal.ofReal (nrm φ (pol r θ)) ^ 2
      ≤ (∫⁻ s in Ioc 1 r, ENNReal.ofReal (√(s⁻¹)) * ENNReal.ofReal (√(s * Dr φ s θ))) ^ 2 :=
        pow_le_pow_left₀ zero_le hA 2
    _ ≤ ENNReal.ofReal (log r) * ∫⁻ s in Ioc 1 r, ENNReal.ofReal (s * Dr φ s θ) := ray_holder hr1
    _ ≤ ENNReal.ofReal (log r) * Q φ R θ := mul_le_mul' le_rfl hB

lemma radial_ae (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0) (R : ℝ) :
    ∀ᵐ p ∂(volume.restrict (P R)),
      ENNReal.ofReal (normSq φ (pol p.1 p.2)) ≤ ENNReal.ofReal (log p.1) * Q φ R p.2 := by
  have h2 : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), p.2 ∈ Ioo (-π) π →
      ∀ᵐ s : ℝ, 0 < s → DifferentiableAt ℝ φ (pol s p.2) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_ray hφ)
  rw [← Measure.volume_eq_prod] at h2
  filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem (measurableSet_P R)] with p hp hpP
  exact radial_bound hφ h1 hpP.1 (hp hpP.2)

/-! ## The circle step -/

section Circle

variable {w : ℝ → ℝ} {Kw : ℝ≥0}

lemma intervalIntegrable_absMulDeriv (hw : LipschitzWith Kw w) (c d : ℝ) :
    IntervalIntegrable (fun s => |w s| * |deriv w s|) volume c d := by
  have hac : AbsolutelyContinuousOnInterval w c d :=
    (hw.lipschitzOnWith (s := uIcc c d)).absolutelyContinuousOnInterval
  exact hac.intervalIntegrable_deriv.abs.continuousOn_mul hw.continuous.abs.continuousOn

lemma abs_sq_sub_le (hw : LipschitzWith Kw w) {c d : ℝ} (hcd : c ≤ d) :
    |w d ^ 2 - w c ^ 2| ≤ 2 * ∫ s in c..d, |w s| * |deriv w s| := by
  have hac : AbsolutelyContinuousOnInterval w c d :=
    (hw.lipschitzOnWith (s := uIcc c d)).absolutelyContinuousOnInterval
  have hftc := (hac.fun_mul hac).integral_deriv_eq_sub
  have hae : ∀ᵐ s ∂volume, s ∈ Ι c d →
      |deriv (fun y => w y * w y) s| = 2 * (|w s| * |deriv w s|) := by
    filter_upwards [hw.ae_differentiableAt] with s hs _
    have hd : HasDerivAt (fun y => w y * w y) (deriv w s * w s + w s * deriv w s) s :=
      hs.hasDerivAt.mul hs.hasDerivAt
    rw [hd.deriv]
    have : deriv w s * w s + w s * deriv w s = 2 * (w s * deriv w s) := by ring
    rw [this, abs_mul, abs_mul, abs_two]
  calc |w d ^ 2 - w c ^ 2| = |∫ s in c..d, deriv (fun y => w y * w y) s| := by
        rw [hftc, pow_two, pow_two]
    _ ≤ ∫ s in c..d, |deriv (fun y => w y * w y) s| :=
        intervalIntegral.abs_integral_le_integral_abs hcd
    _ = ∫ s in c..d, 2 * (|w s| * |deriv w s|) := intervalIntegral.integral_congr_ae hae
    _ = 2 * ∫ s in c..d, |w s| * |deriv w s| := intervalIntegral.integral_const_mul _ _

/-- Going both ways round the circle: w(x)² ≤ w(y)² + ∫_a^b |w||w'| when w(a) = w(b). -/
lemma circle_real (hw : LipschitzWith Kw w) {a b : ℝ} (hper : w a = w b) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    w x ^ 2 ≤ w y ^ 2 + ∫ s in a..b, |w s| * |deriv w s| := by
  have hI := fun c d => intervalIntegrable_absMulDeriv hw c d
  rcases le_total y x with hyx | hxy
  · have h1 := abs_le.1 (abs_sq_sub_le hw hyx)
    have h2 := abs_le.1 (abs_sq_sub_le hw hx.2)
    have h3 := abs_le.1 (abs_sq_sub_le hw hy.1)
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hI a y) (hI y x)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hI a x) (hI x b)
    rw [hper] at h3
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · have h1 := abs_le.1 (abs_sq_sub_le hw hxy)
    have h2 := abs_le.1 (abs_sq_sub_le hw hx.1)
    have h3 := abs_le.1 (abs_sq_sub_le hw hy.2)
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hI a x) (hI x y)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hI a y) (hI y b)
    rw [hper] at h2
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma circle_avg (hw : LipschitzWith Kw w) {a b : ℝ} (hab : a < b) (hper : w a = w b) {x : ℝ}
    (hx : x ∈ Icc a b) :
    w x ^ 2 ≤ 1 / (b - a) * (∫ s in a..b, w s ^ 2) + ∫ s in a..b, |w s| * |deriv w s| := by
  have hJi : IntervalIntegrable (fun s => w s ^ 2) volume a b :=
    (hw.continuous.pow 2).intervalIntegrable _ _
  have hmono : ∫ y in a..b, w x ^ 2 ≤
      ∫ y in a..b, (w y ^ 2 + ∫ s in a..b, |w s| * |deriv w s|) :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hJi.add intervalIntegrable_const) (fun y hy => circle_real hw hper hx hy)
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hJi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hmono
  have hba : 0 < b - a := by linarith
  have hba' : b - a ≠ 0 := hba.ne'
  calc w x ^ 2 = 1 / (b - a) * ((b - a) * w x ^ 2) := by
        rw [← mul_assoc, one_div_mul_cancel hba', one_mul]
    _ ≤ 1 / (b - a) * ((∫ s in a..b, w s ^ 2) + (b - a) * ∫ s in a..b, |w s| * |deriv w s|) :=
        mul_le_mul_of_nonneg_left hmono (one_div_pos.2 hba).le
    _ = 1 / (b - a) * (∫ s in a..b, w s ^ 2) + ∫ s in a..b, |w s| * |deriv w s| := by
        rw [mul_add, ← mul_assoc, one_div_mul_cancel hba', one_mul]

end Circle

lemma circle_bound (hφ : LipschitzWith K φ) {r : ℝ} (hr : 0 < r)
    (hd : ∀ᵐ θ : ℝ, θ ∈ Ioo (-π) π → DifferentiableAt ℝ φ (pol r θ)) {θ : ℝ}
    (hθ : θ ∈ Icc (-π) π) :
    ENNReal.ofReal (normSq φ (pol r θ)) ≤ ENNReal.ofReal (1 / (2 * π)) * Acirc φ r + Pcirc φ r := by
  have hw : LipschitzWith _ (fun t => nrm φ (pol r t)) := (nrm_lip hφ).comp (lip_arc r)
  have hper : nrm φ (pol r (-π)) = nrm φ (pol r π) := by
    simp only [pol, cos_neg, sin_neg, sin_pi, neg_zero]
  have hab : -π < π := by linarith [pi_pos]
  have hc := circle_avg hw hab hper hθ
  rw [show π - -π = 2 * π by ring] at hc
  have hJi : IntervalIntegrable (fun t => nrm φ (pol r t) ^ 2) volume (-π) π :=
    (hw.continuous.pow 2).intervalIntegrable _ _
  have hJ : 0 ≤ ∫ t in (-π)..π, nrm φ (pol r t) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun t _ => sq_nonneg _
  have hI : 0 ≤ ∫ t in (-π)..π, |nrm φ (pol r t)| * |deriv (fun t => nrm φ (pol r t)) t| :=
    intervalIntegral.integral_nonneg hab.le fun t _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hJe : ENNReal.ofReal (∫ t in (-π)..π, nrm φ (pol r t) ^ 2) = Acirc φ r := by
    rw [intervalIntegral.integral_of_le hab.le, ofReal_integral_eq_lintegral_ofReal hJi.1
      (Eventually.of_forall fun _ => sq_nonneg _), Acirc, setLIntegral_congr Ioo_ae_eq_Ioc]
    exact lintegral_congr fun t => by rw [nrm_sq]
  have hIe : ENNReal.ofReal (∫ t in (-π)..π, |nrm φ (pol r t)| *
      |deriv (fun t => nrm φ (pol r t)) t|) ≤ Pcirc φ r := by
    rw [intervalIntegral.integral_of_le hab.le, ofReal_integral_eq_lintegral_ofReal
      (intervalIntegrable_absMulDeriv hw (-π) π).1
      (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      ← setLIntegral_congr Ioo_ae_eq_Ioc, Pcirc]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioo] with t ht htI
    refine ENNReal.ofReal_le_ofReal ?_
    have hD := deriv_arc_sq_le (ht htI)
    have hs : √(r ^ 2 * Dt φ r t) = r * √(Dt φ r t) := by
      rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    have habs : |deriv (fun t => nrm φ (pol r t)) t| ≤ r * √(Dt φ r t) :=
      hs ▸ Real.abs_le_sqrt hD
    rw [abs_of_nonneg (nrm_nonneg _)]
    exact mul_le_mul_of_nonneg_left habs (nrm_nonneg _)
  have hmain : normSq φ (pol r θ) ≤ 1 / (2 * π) * (∫ t in (-π)..π, nrm φ (pol r t) ^ 2) +
      ∫ t in (-π)..π, |nrm φ (pol r t)| * |deriv (fun t => nrm φ (pol r t)) t| := by
    rw [← nrm_sq]; exact hc
  calc ENNReal.ofReal (normSq φ (pol r θ))
      ≤ ENNReal.ofReal (1 / (2 * π) * (∫ t in (-π)..π, nrm φ (pol r t) ^ 2) +
      ∫ t in (-π)..π, |nrm φ (pol r t)| * |deriv (fun t => nrm φ (pol r t)) t|) :=
        ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal (1 / (2 * π)) * ENNReal.ofReal (∫ t in (-π)..π, nrm φ (pol r t) ^ 2) +
        ENNReal.ofReal (∫ t in (-π)..π, |nrm φ (pol r t)| *
          |deriv (fun t => nrm φ (pol r t)) t|) := by
        rw [ENNReal.ofReal_add (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * π)) hJ) hI,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * π))]
    _ ≤ _ := by rw [hJe]; gcongr

lemma circle_ae (hφ : LipschitzWith K φ) (R : ℝ) :
    ∀ᵐ p ∂(volume.restrict (P R)), ENNReal.ofReal (normSq φ (pol p.1 p.2)) ≤
      ENNReal.ofReal (1 / (2 * π)) * Acirc φ p.1 + Pcirc φ p.1 := by
  have h2 : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), 0 < p.1 →
      ∀ᵐ θ : ℝ, θ ∈ Ioo (-π) π → DifferentiableAt ℝ φ (pol p.1 θ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_arc hφ)
  rw [← Measure.volume_eq_prod] at h2
  filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem (measurableSet_P R)] with p hp hpP
  have hr : 0 < p.1 := lt_trans one_pos hpP.1.1
  exact circle_bound hφ hr (hp hr) (Ioo_subset_Icc_self hpP.2)

/-! ## Measurability, finiteness, energy splitting -/

lemma continuous_normSq (hφ : LipschitzWith K φ) : Continuous (normSq φ) :=
  continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hφ.continuous).pow 2

lemma gradSq_nonneg (x : Point) : 0 ≤ gradSq φ x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma measurable_gradSq : Measurable (gradSq φ) := by
  unfold gradSq
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
  exact ((measurable_pi_apply k).comp (measurable_fderiv_apply_const ℝ φ (axis i))).pow_const 2

lemma partialD_sq_le (hφ : LipschitzWith K φ) (i k : Idx) (x : Point) :
    partialD i φ x k ^ 2 ≤ (K : ℝ) ^ 2 := by
  have h1 : ‖partialD i φ x k‖ ≤ ‖partialD i φ x‖ := norm_le_pi_norm _ k
  have h2 : ‖partialD i φ x‖ ≤ K * ‖axis i‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hφ) (norm_nonneg _))
  have h3 : ‖axis i‖ ≤ 1 := by fin_cases i <;> simp [axis]
  have h4 : |partialD i φ x k| ≤ K := by
    rw [← Real.norm_eq_abs]
    exact h1.trans (h2.trans (mul_le_of_le_one_right K.2 h3))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h4 2

lemma gradSq_le (hφ : LipschitzWith K φ) (x : Point) : gradSq φ x ≤ 4 * (K : ℝ) ^ 2 := by
  have := partialD_sq_le hφ
  simp only [gradSq, Fin.sum_univ_two]
  linarith [this 0 0 x, this 0 1 x, this 1 0 x, this 1 1 x]

lemma annulus_subset_ball (R : ℝ) : annulus R ⊆ Metric.closedBall (0 : Point) R := by
  intro x hx
  have hx' : 1 < radius x ∧ radius x < R := hx
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have a1 : |x.1| ≤ radius x := Real.abs_le_sqrt (by nlinarith [sq_nonneg x.2])
  have a2 : |x.2| ≤ radius x := Real.abs_le_sqrt (by nlinarith [sq_nonneg x.1])
  exact max_le (by linarith) (by linarith)

lemma E_ne_top (hφ : LipschitzWith K φ) (R : ℝ) :
    ∫⁻ x in annulus R, ENNReal.ofReal (gradSq φ x) ≠ ∞ := by
  refine (lt_of_le_of_lt (setLIntegral_mono' (measurableSet_annulus R)
    (fun x _ => ENNReal.ofReal_le_ofReal (gradSq_le hφ x))) ?_).ne
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono (annulus_subset_ball R)).trans_lt measure_closedBall_lt_top)

lemma measurable_Q (R : ℝ) : Measurable (fun θ => Q φ R θ) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * Dr φ p.1 p.2)) :=
    (measurable_fst.mul measurable_Dr).ennreal_ofReal
  exact hm.lintegral_prod_left'

lemma lintegral_Q (R : ℝ) : ∫⁻ θ in Ioo (-π) π, Q φ R θ = Er φ R := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * Dr φ p.1 p.2)) :=
    (measurable_fst.mul measurable_Dr).ennreal_ofReal
  unfold Q Er
  rw [restrict_P, lintegral_prod _ hm.aemeasurable,
    lintegral_lintegral_swap (μ := volume.restrict (Ioo 1 R)) (ν := volume.restrict (Ioo (-π) π))
      (f := fun s θ => ENNReal.ofReal (s * Dr φ s θ)) hm.aemeasurable]

lemma E_split (R : ℝ) :
    ∫⁻ x in annulus R, ENNReal.ofReal (gradSq φ x) = Er φ R + Et φ R := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * Dr φ p.1 p.2)) :=
    (measurable_fst.mul measurable_Dr).ennreal_ofReal
  rw [lintegral_annulus, Er, Et, ← lintegral_add_left hm]
  refine setLIntegral_congr_fun (measurableSet_P R) fun p hp => ?_
  have hr : 0 ≤ p.1 := (lt_trans one_pos hp.1.1).le
  rw [gradSq_pol, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add (mul_nonneg hr (Dr_nonneg _ _))
    (mul_nonneg hr (Dt_nonneg _ _)), mul_add]

lemma lintegral_r_mul_circ (R : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r in Ioo 1 R, ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (r, θ) =
      ∫⁻ p in P R, ENNReal.ofReal p.1 * f p := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f p) :=
    measurable_fst.ennreal_ofReal.mul hf
  rw [restrict_P, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun r => ?_
  show _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * f (r, θ)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-! ## The weighted L² bound (T_D) -/

/-- Polar form of the weighted bound: the radial step, integrated with any weight G ≤ V/(r log r). -/
lemma weighted_polar (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0) {R : ℝ}
    (V : ℝ → ℝ≥0∞) (hV : AEMeasurable V (volume.restrict (Ioo 1 R))) (G : Point → ℝ≥0∞)
    (hGV : ∀ p ∈ P R, ENNReal.ofReal p.1 * ENNReal.ofReal (log p.1) * G (pol p.1 p.2) ≤ V p.1) :
    ∫⁻ p in P R, ENNReal.ofReal p.1 * (ENNReal.ofReal (normSq φ (pol p.1 p.2)) * G (pol p.1 p.2))
      ≤ (∫⁻ r in Ioo 1 R, V r) * Er φ R := by
  calc _ ≤ ∫⁻ p in P R, V p.1 * Q φ R p.2 := by
        refine lintegral_mono_ae ?_
        filter_upwards [radial_ae hφ h1 R, ae_restrict_mem (measurableSet_P R)] with p hp hpP
        calc ENNReal.ofReal p.1 * (ENNReal.ofReal (normSq φ (pol p.1 p.2)) * G (pol p.1 p.2))
            ≤ ENNReal.ofReal p.1 * ((ENNReal.ofReal (log p.1) * Q φ R p.2) * G (pol p.1 p.2)) := by
              gcongr
          _ = (ENNReal.ofReal p.1 * ENNReal.ofReal (log p.1) * G (pol p.1 p.2)) * Q φ R p.2 := by
              ring
          _ ≤ V p.1 * Q φ R p.2 := mul_le_mul' (hGV p hpP) le_rfl
    _ = (∫⁻ r in Ioo 1 R, V r) * ∫⁻ θ in Ioo (-π) π, Q φ R θ := by
        rw [restrict_P]; exact lintegral_prod_mul hV (measurable_Q R).aemeasurable
    _ = _ := by rw [lintegral_Q]

/-- **T_D inequality, lintegral form.** For |m x| ≤ F(|x|) on D:
∫_D |φ|² m² ≤ (∫_D |∇φ|²) · ∫_{(1,R)} r log r F(r)² dr. -/
theorem weighted_l2_lintegral (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0)
    {R : ℝ} {m : Point → ℝ} {F : ℝ → ℝ} (hm : ∀ x ∈ annulus R, |m x| ≤ F (radius x))
    (hF : AEMeasurable (fun r => ENNReal.ofReal (r * log r * F r ^ 2)) (volume.restrict (Ioo 1 R))) :
    ∫⁻ x in annulus R, ENNReal.ofReal (normSq φ x * m x ^ 2) ≤
      (∫⁻ x in annulus R, ENNReal.ofReal (gradSq φ x)) *
        ∫⁻ r in Ioo 1 R, ENNReal.ofReal (r * log r * F r ^ 2) := by
  rw [lintegral_annulus, E_split]
  calc _ = ∫⁻ p in P R, ENNReal.ofReal p.1 * (ENNReal.ofReal (normSq φ (pol p.1 p.2)) *
        ENNReal.ofReal (m (pol p.1 p.2) ^ 2)) := by
        refine lintegral_congr fun p => ?_
        rw [ENNReal.ofReal_mul (normSq_nonneg _)]
    _ ≤ (∫⁻ r in Ioo 1 R, ENNReal.ofReal (r * log r * F r ^ 2)) * Er φ R := by
        refine weighted_polar hφ h1 _ hF (fun x => ENNReal.ofReal (m x ^ 2)) fun p hp => ?_
        have hr : 0 ≤ p.1 := (lt_trans one_pos hp.1.1).le
        have hl : 0 ≤ log p.1 := log_nonneg hp.1.1.le
        have hrad := radius_pol hr p.2
        have hmem : pol p.1 p.2 ∈ annulus R := by
          show 1 < radius (pol p.1 p.2) ∧ radius (pol p.1 p.2) < R
          rw [hrad]; exact hp.1
        have hmF : |m (pol p.1 p.2)| ≤ F p.1 := by
          have := hm _ hmem
          rwa [hrad] at this
        have hsq : m (pol p.1 p.2) ^ 2 ≤ F p.1 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmF 2
        rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul (mul_nonneg hr hl)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq (mul_nonneg hr hl))
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' le_self_add le_rfl

/-- **T_D inequality.** For φ Lipschitz vanishing on the unit circle, m measurable and
|m x| ≤ F(|x|) on D = {1 < |x| < R}, with r log r F(r)² integrable on (1, R):
∫_D |φ|² m² ≤ (∫_D |∇φ|²) · ∫_{(1,R)} r log r F(r)² dr. -/
theorem weighted_l2 (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0) {R : ℝ}
    {m : Point → ℝ} (hmm : AEStronglyMeasurable m (volume.restrict (annulus R))) {F : ℝ → ℝ}
    (hm : ∀ x ∈ annulus R, |m x| ≤ F (radius x))
    (hF : IntegrableOn (fun r => r * log r * F r ^ 2) (Ioo 1 R)) :
    ∫ x in annulus R, normSq φ x * m x ^ 2 ≤
      (∫ x in annulus R, gradSq φ x) * ∫ r in Ioo 1 R, r * log r * F r ^ 2 := by
  have hW0 : 0 ≤ᵐ[volume.restrict (Ioo 1 R)] fun r => r * log r * F r ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg (mul_nonneg (by linarith [hr.1]) (log_nonneg hr.1.le)) (sq_nonneg _)
  have hL := weighted_l2_lintegral hφ h1 hm hF.1.aemeasurable.ennreal_ofReal
  rw [← ofReal_integral_eq_lintegral_ofReal hF hW0] at hL
  have hfin := E_ne_top hφ R
  have hT := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) hL
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg_of_ae hW0)] at hT
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg (normSq_nonneg x) (sq_nonneg _))
      ((continuous_normSq hφ).aestronglyMeasurable.mul (hmm.pow 2)),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => gradSq_nonneg x)
      measurable_gradSq.aestronglyMeasurable]
  exact hT

/-! ## The C₄ inequality -/

lemma lintegral_r_log {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ r in Ioo 1 R, ENNReal.ofReal r * ENNReal.ofReal (log r) =
      ENNReal.ofReal (R ^ 2 * log R / 2 - R ^ 2 / 4 + 1 / 4) := by
  have hcont : Continuous fun r : ℝ => r * log r := continuous_mul_log
  have e : ∫⁻ r in Ioo 1 R, ENNReal.ofReal r * ENNReal.ofReal (log r) =
      ∫⁻ r in Ioo 1 R, ENNReal.ofReal (r * log r) :=
    setLIntegral_congr_fun measurableSet_Ioo
      (fun r hr => (ENNReal.ofReal_mul (by linarith [hr.1] : (0 : ℝ) ≤ r)).symm)
  rw [e]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 1 R)] fun r : ℝ => r * log r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg (by linarith [hr.1]) (log_nonneg hr.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hcont.integrableOn_Icc (a := 1) (b := R)).mono_set Ioo_subset_Icc_self) hnn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => r ^ 2 * log r / 2 - r ^ 2 / 4) (fun x hx => ?_)
      (hcont.intervalIntegrable _ _)]
  · congr 1
    simp only [one_pow, Real.log_one, mul_zero, zero_div, zero_sub]
    ring
  · rw [uIcc_of_le hR] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le one_pos hx.1).ne'
    have h := (((hasDerivAt_pow 2 x).mul (hasDerivAt_log hx0)).div_const 2).sub
      ((hasDerivAt_pow 2 x).div_const 4)
    refine h.congr_deriv ?_
    have hx2 : x ^ 2 * x⁻¹ = x := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, hx2]
    push_cast
    ring

lemma log_1600_le : log 1600 ≤ 7.4315 := by
  have e : (1600 : ℝ) = 2 ^ 10 * (5 / 4) ^ 2 := by norm_num
  have h2 := Real.log_two_lt_d9
  have h5 : log (5 / 4 : ℝ) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  linarith

lemma log_1600_ge : 6.9 ≤ log 1600 := by
  have e : (1600 : ℝ) = 2 ^ 10 * (5 / 4) ^ 2 := by norm_num
  have h2 := Real.log_two_gt_d9
  have h5 : 0 ≤ log (5 / 4 : ℝ) := Real.log_nonneg (by norm_num)
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  linarith

/-- The constant ∫_1^{1600} r log r dr. -/
def Kc : ℝ := 1600 ^ 2 * log 1600 / 2 - 1600 ^ 2 / 4 + 1 / 4

/-- The product bound before the numerics. -/
lemma c4_core (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0) :
    ∫⁻ x in annulus 1600, ENNReal.ofReal (normSq φ x ^ 2) ≤
      (ENNReal.ofReal (1 / (2 * π)) * (ENNReal.ofReal Kc * Er φ 1600) + ENNReal.ofReal 1600 *
        (ENNReal.ofReal (1 / 11868) * (ENNReal.ofReal Kc * Er φ 1600) +
          ENNReal.ofReal 2967 * Et φ 1600)) * (ENNReal.ofReal (log 1600) * Er φ 1600) := by
  have hR1 : (1 : ℝ) ≤ 1600 := by norm_num
  have hmn : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (normSq φ (pol p.1 p.2))) :=
    ((continuous_normSq hφ).comp continuous_pol).measurable.ennreal_ofReal
  have hmP : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (nrm φ (pol p.1 p.2) * (p.1 * √(Dt φ p.1 p.2)))) :=
    ((((nrm_lip hφ).continuous.comp continuous_pol).measurable).mul
      (measurable_fst.mul (Real.continuous_sqrt.measurable.comp measurable_Dt))).ennreal_ofReal
  have hmA : Measurable (fun r => Acirc φ r) := hmn.lintegral_prod_right'
  have hmPc : Measurable (fun r => Pcirc φ r) := hmP.lintegral_prod_right'
  -- the L² bound
  have hM2 : ∫⁻ p in P 1600, ENNReal.ofReal p.1 * ENNReal.ofReal (normSq φ (pol p.1 p.2)) ≤
      ENNReal.ofReal Kc * Er φ 1600 := by
    have h := weighted_polar hφ h1 (R := 1600)
      (fun r => ENNReal.ofReal r * ENNReal.ofReal (log r))
      ((ENNReal.measurable_ofReal.mul measurable_log.ennreal_ofReal).aemeasurable)
      (fun _ => 1) (fun p _ => by simp only [mul_one, le_refl])
    simp only [mul_one] at h
    rw [lintegral_r_log hR1] at h
    exact h
  -- the angular term
  have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / 11868) *
      (ENNReal.ofReal p.1 * ENNReal.ofReal (normSq φ (pol p.1 p.2)))) :=
    measurable_const.mul (measurable_fst.ennreal_ofReal.mul hmn)
  have hPt : ∫⁻ p in P 1600, ENNReal.ofReal p.1 *
      ENNReal.ofReal (nrm φ (pol p.1 p.2) * (p.1 * √(Dt φ p.1 p.2))) ≤
      ENNReal.ofReal 1600 * (ENNReal.ofReal (1 / 11868) *
        (∫⁻ p in P 1600, ENNReal.ofReal p.1 * ENNReal.ofReal (normSq φ (pol p.1 p.2))) +
        ENNReal.ofReal 2967 * Et φ 1600) := by
    calc _ ≤ ∫⁻ p in P 1600, ENNReal.ofReal 1600 * (ENNReal.ofReal (1 / 11868) *
          (ENNReal.ofReal p.1 * ENNReal.ofReal (normSq φ (pol p.1 p.2))) +
          ENNReal.ofReal 2967 * ENNReal.ofReal (p.1 * Dt φ p.1 p.2)) := by
          refine setLIntegral_mono' (measurableSet_P 1600) fun p hp => ?_
          have hr : 0 ≤ p.1 := (lt_trans one_pos hp.1.1).le
          have hrR : p.1 ≤ 1600 := hp.1.2.le
          have he : 0 ≤ nrm φ (pol p.1 p.2) := nrm_nonneg _
          have ht : 0 ≤ √(Dt φ p.1 p.2) := Real.sqrt_nonneg _
          have hn : normSq φ (pol p.1 p.2) = nrm φ (pol p.1 p.2) ^ 2 := (nrm_sq _).symm
          have hD : Dt φ p.1 p.2 = √(Dt φ p.1 p.2) ^ 2 := (Real.sq_sqrt (Dt_nonneg _ _)).symm
          have hreal : ∀ e t : ℝ, 0 ≤ e → 0 ≤ t → p.1 * (e * (p.1 * t)) ≤
              1600 * (1 / 11868 * (p.1 * e ^ 2) + 2967 * (p.1 * t ^ 2)) := by
            intro e t he ht
            have hamgm : e * t ≤ 1 / 11868 * e ^ 2 + 2967 * t ^ 2 := by
              nlinarith [sq_nonneg (e - 5934 * t)]
            calc p.1 * (e * (p.1 * t)) = p.1 * (p.1 * (e * t)) := by ring
              _ ≤ p.1 * (1600 * (1 / 11868 * e ^ 2 + 2967 * t ^ 2)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hrR hamgm (mul_nonneg he ht) (by norm_num)) hr
              _ = 1600 * (1 / 11868 * (p.1 * e ^ 2) + 2967 * (p.1 * t ^ 2)) := by ring
          have h3 := hreal _ _ he ht
          rw [← hn, ← hD] at h3
          have hx1 : (0 : ℝ) ≤ 1 / 11868 * (p.1 * normSq φ (pol p.1 p.2)) :=
            mul_nonneg (by norm_num) (mul_nonneg hr (normSq_nonneg _))
          have hx2 : (0 : ℝ) ≤ 2967 * (p.1 * Dt φ p.1 p.2) :=
            mul_nonneg (by norm_num) (mul_nonneg hr (Dt_nonneg _ _))
          rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul hr,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 11868),
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2967),
            ← ENNReal.ofReal_add hx1 hx2,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1600)]
          exact ENNReal.ofReal_le_ofReal h3
      _ = _ := by
          unfold Et
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- the product bound
  have hf1 : Measurable (fun r : ℝ => ENNReal.ofReal r *
      (ENNReal.ofReal (1 / (2 * π)) * Acirc φ r + Pcirc φ r)) :=
    ENNReal.measurable_ofReal.mul ((measurable_const.mul hmA).add hmPc)
  have hg1 : Measurable (fun θ => ENNReal.ofReal (log 1600) * Q φ 1600 θ) :=
    measurable_const.mul (measurable_Q 1600)
  have hfa : Measurable (fun r : ℝ => ENNReal.ofReal (1 / (2 * π)) *
      (ENNReal.ofReal r * Acirc φ r)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.mul hmA)
  rw [lintegral_annulus]
  calc _ ≤ ∫⁻ p in P 1600, (ENNReal.ofReal p.1 *
        (ENNReal.ofReal (1 / (2 * π)) * Acirc φ p.1 + Pcirc φ p.1)) *
        (ENNReal.ofReal (log 1600) * Q φ 1600 p.2) := by
        refine lintegral_mono_ae ?_
        filter_upwards [radial_ae hφ h1 1600, circle_ae hφ 1600,
          ae_restrict_mem (measurableSet_P 1600)] with p hrad hcirc hp
        have hr0 : 0 < p.1 := lt_trans one_pos hp.1.1
        have hlog : log p.1 ≤ log 1600 := Real.log_le_log hr0 hp.1.2.le
        have hrad' : ENNReal.ofReal (normSq φ (pol p.1 p.2)) ≤
            ENNReal.ofReal (log 1600) * Q φ 1600 p.2 :=
          hrad.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hlog) le_rfl)
        rw [pow_two, ENNReal.ofReal_mul (normSq_nonneg _), mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' hcirc hrad')
    _ = (∫⁻ r in Ioo 1 1600, ENNReal.ofReal r *
          (ENNReal.ofReal (1 / (2 * π)) * Acirc φ r + Pcirc φ r)) *
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (log 1600) * Q φ 1600 θ := by
        rw [restrict_P]
        exact lintegral_prod_mul hf1.aemeasurable hg1.aemeasurable
    _ = (ENNReal.ofReal (1 / (2 * π)) *
          (∫⁻ p in P 1600, ENNReal.ofReal p.1 * ENNReal.ofReal (normSq φ (pol p.1 p.2))) +
          ∫⁻ p in P 1600, ENNReal.ofReal p.1 *
            ENNReal.ofReal (nrm φ (pol p.1 p.2) * (p.1 * √(Dt φ p.1 p.2)))) *
        (ENNReal.ofReal (log 1600) * Er φ 1600) := by
        rw [lintegral_const_mul _ (measurable_Q 1600), lintegral_Q]
        congr 1
        have e1 : ∀ r : ℝ, ENNReal.ofReal r *
            (ENNReal.ofReal (1 / (2 * π)) * Acirc φ r + Pcirc φ r) =
            ENNReal.ofReal (1 / (2 * π)) * (ENNReal.ofReal r * Acirc φ r) +
              ENNReal.ofReal r * Pcirc φ r := fun r => by ring
        simp_rw [e1]
        have hfb : Measurable (fun r : ℝ => ENNReal.ofReal r * Acirc φ r) :=
          ENNReal.measurable_ofReal.mul hmA
        rw [lintegral_add_left hfa, lintegral_const_mul _ hfb]
        unfold Acirc Pcirc
        rw [lintegral_r_mul_circ 1600 hmn, lintegral_r_mul_circ 1600 hmP]
    _ ≤ _ := by
        gcongr ?_ * _
        exact add_le_add (mul_le_mul' le_rfl hM2) (hPt.trans (by gcongr))

lemma c4_numeric (A B : ℝ≥0∞) :
    (ENNReal.ofReal (1 / (2 * π)) * (ENNReal.ofReal Kc * A) + ENNReal.ofReal 1600 *
        (ENNReal.ofReal (1 / 11868) * (ENNReal.ofReal Kc * A) + ENNReal.ofReal 2967 * B)) *
      (ENNReal.ofReal (log 1600) * A) ≤ ENNReal.ofReal (66.5 ^ 4) * (A + B) ^ 2 := by
  have hLu := log_1600_le
  have hLl := log_1600_ge
  have hL0 : 0 ≤ log 1600 := by linarith
  have hK0 : 0 ≤ Kc := by unfold Kc; nlinarith
  have hKu : Kc ≤ 8872320.25 := by unfold Kc; nlinarith
  have hpi : 1 / (2 * π) ≤ 1 / 6.28 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d2])
  have hpi0 : (0 : ℝ) ≤ 1 / (2 * π) := by positivity
  have hα : (1 / (2 * π) * Kc + 1600 * (1 / 11868) * Kc) * log 1600 ≤ 66.5 ^ 4 := by
    have h1' : (1 / (2 * π) + 1600 * (1 / 11868)) * Kc ≤
        (1 / 6.28 + 1600 * (1 / 11868)) * 8872320.25 :=
      mul_le_mul (by linarith) hKu hK0 (by norm_num)
    have h2' : (1 / (2 * π) + 1600 * (1 / 11868)) * Kc * log 1600 ≤
        (1 / 6.28 + 1600 * (1 / 11868)) * 8872320.25 * 7.4315 :=
      mul_le_mul h1' hLu hL0 (by norm_num)
    calc (1 / (2 * π) * Kc + 1600 * (1 / 11868) * Kc) * log 1600
        = (1 / (2 * π) + 1600 * (1 / 11868)) * Kc * log 1600 := by ring
      _ ≤ _ := h2'
      _ ≤ 66.5 ^ 4 := by norm_num
  have hβ : 1600 * 2967 * log 1600 ≤ 2 * 66.5 ^ 4 := by nlinarith
  have hX1 : 0 ≤ 1 / (2 * π) * Kc := mul_nonneg hpi0 hK0
  have hX2 : (0 : ℝ) ≤ 1600 * (1 / 11868) * Kc := mul_nonneg (by norm_num) hK0
  have hαe : ENNReal.ofReal ((1 / (2 * π) * Kc + 1600 * (1 / 11868) * Kc) * log 1600) =
      (ENNReal.ofReal (1 / (2 * π)) * ENNReal.ofReal Kc + ENNReal.ofReal 1600 *
        ENNReal.ofReal (1 / 11868) * ENNReal.ofReal Kc) * ENNReal.ofReal (log 1600) := by
    rw [ENNReal.ofReal_mul (add_nonneg hX1 hX2), ENNReal.ofReal_add hX1 hX2,
      ENNReal.ofReal_mul hpi0, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1600 * (1 / 11868)),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1600)]
  have hβe : ENNReal.ofReal (1600 * 2967 * log 1600) =
      ENNReal.ofReal 1600 * ENNReal.ofReal 2967 * ENNReal.ofReal (log 1600) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1600 * 2967),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1600)]
  have hαγ := ENNReal.ofReal_le_ofReal hα
  have hβγ : ENNReal.ofReal (1600 * 2967 * log 1600) ≤ 2 * ENNReal.ofReal (66.5 ^ 4) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal hβ
  calc _ = (ENNReal.ofReal ((1 / (2 * π) * Kc + 1600 * (1 / 11868) * Kc) * log 1600) * A +
        ENNReal.ofReal (1600 * 2967 * log 1600) * B) * A := by rw [hαe, hβe]; ring
    _ = ENNReal.ofReal ((1 / (2 * π) * Kc + 1600 * (1 / 11868) * Kc) * log 1600) * A ^ 2 +
        ENNReal.ofReal (1600 * 2967 * log 1600) * (A * B) := by ring
    _ ≤ ENNReal.ofReal (66.5 ^ 4) * A ^ 2 + (2 * ENNReal.ofReal (66.5 ^ 4)) * (A * B) :=
        add_le_add (mul_le_mul' hαγ le_rfl) (mul_le_mul' hβγ le_rfl)
    _ ≤ ENNReal.ofReal (66.5 ^ 4) * A ^ 2 + (2 * ENNReal.ofReal (66.5 ^ 4)) * (A * B) +
        ENNReal.ofReal (66.5 ^ 4) * B ^ 2 := le_self_add
    _ = ENNReal.ofReal (66.5 ^ 4) * (A + B) ^ 2 := by ring

/-- The C₄ inequality in ℝ≥0∞ form. -/
theorem c4_lintegral (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0) :
    ∫⁻ x in annulus 1600, ENNReal.ofReal (normSq φ x ^ 2) ≤
      ENNReal.ofReal (66.5 ^ 4) * (∫⁻ x in annulus 1600, ENNReal.ofReal (gradSq φ x)) ^ 2 := by
  rw [E_split]
  exact (c4_core hφ h1).trans (c4_numeric _ _)

/-- **C₄ inequality on D = {1 < |x| < 1600}.** For φ Lipschitz vanishing on the unit circle:
∫_D (|φ|²)² ≤ 66.5⁴ (∫_D |∇φ|²)², i.e. ‖φ‖_{4,D} ≤ 66.5 ‖∇φ‖_{2,D}. -/
theorem c4_inequality (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0) :
    ∫ x in annulus 1600, normSq φ x ^ 2 ≤ 66.5 ^ 4 * (∫ x in annulus 1600, gradSq φ x) ^ 2 := by
  have hL := c4_lintegral hφ h1
  have hfin := E_ne_top hφ 1600
  have hT := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top hfin)) hL
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)] at hT
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
      ((continuous_normSq hφ).pow 2).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => gradSq_nonneg x)
      measurable_gradSq.aestronglyMeasurable]
  exact hT

end Annulus
end Karman.Wake

#print axioms Karman.Wake.Annulus.c4_inequality
#print axioms Karman.Wake.Annulus.weighted_l2
#print axioms Karman.Wake.Annulus.weighted_l2_lintegral
