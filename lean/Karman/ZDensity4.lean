import Karman.Statement
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Z-density, step 4a: the stream function of a divergence-free complex field

For y : ℝ² → ℂ² of class C¹ with ∂₀y₀ + ∂₁y₁ = 0 everywhere, the Poincaré-lemma stream
s(x) = ∫₀¹ (x₂ y₀(tx) − x₁ y₁(tx)) dt has ∂₀s = −y₁ and ∂₁s = y₀ on all of ℝ², and s is C^∞ when y is.
Adapted from `StreamLift.lean` (real fields, divergence on r < 3) to complex fields with global divergence.
(Step 4 of `../notes/lean/z-density-spec.md` uses the stream normalised at −∞ in x₁; any stream works, and this
one needs no improper integral.)
-/

noncomputable section
namespace Karman.Wake.ZDens
open MeasureTheory Set Filter
open scoped Topology ContDiff Interval

/-- The integrand of the stream. -/
def streamG (y : Field ℂ) (p : Point × ℝ) : ℂ :=
  (p.1.2 : ℂ) * y (p.2 • p.1) 0 - (p.1.1 : ℂ) * y (p.2 • p.1) 1

/-- The Poincaré-lemma stream of `y`. -/
def stream (y : Field ℂ) (x : Point) : ℂ :=
  ∫ t in (0 : ℝ)..1, ((x.2 : ℂ) * y (t • x) 0 - (x.1 : ℂ) * y (t • x) 1)

/-- Global divergence condition, componentwise. -/
def Sol (y : Field ℂ) : Prop :=
  ∀ z : Point, partialD 0 (fun w => y w 0) z + partialD 1 (fun w => y w 1) z = 0

/-- Differentiation under the integral over `[0,1]` for a `C¹` integrand. -/
lemma hasFDerivAt_paramC (G : Point × ℝ → ℂ) (hG : ContDiff ℝ 1 G) (x₀ : Point) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, G (x, t))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ G (x₀, t)).comp (ContinuousLinearMap.inl ℝ Point ℝ)) x₀ := by
  have hc : Continuous fun p : Point × ℝ =>
      (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ Point ℝ) :=
    (hG.continuous_fderiv one_ne_zero).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  have hsec : ∀ x : Point, Continuous fun t : ℝ => (x, t) :=
    fun x => continuous_const.prodMk continuous_id
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (F' := fun x t => (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ Point ℝ))
    (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun x => (hG.continuous.comp (hsec x)).aestronglyMeasurable
  · exact (hG.continuous.comp (hsec x₀)).intervalIntegrable 0 1
  · exact (hc.comp (hsec x₀)).aestronglyMeasurable
  · refine ae_of_all _ fun t ht x hx => hC (x, t) (Set.mk_mem_prod
      (Metric.ball_subset_closedBall hx) ?_)
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · refine ae_of_all _ fun t _ x _ => ?_
    exact ((hG.differentiable one_ne_zero) (x, t)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)

lemma hasFDerivAt_ofReal_snd (x : Point) :
    HasFDerivAt (fun z : Point => (z.2 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
  Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_snd)

lemma hasFDerivAt_ofReal_fst (x : Point) :
    HasFDerivAt (fun z : Point => (z.1 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) x :=
  Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_fst)

lemma contDiff_streamG {y : Field ℂ} (hy : ContDiff ℝ 1 y) : ContDiff ℝ 1 (streamG y) := by
  have h0 : ContDiff ℝ 1 fun z : Point => y z 0 := contDiff_pi.mp hy 0
  have h1 : ContDiff ℝ 1 fun z : Point => y z 1 := contDiff_pi.mp hy 1
  have hs : ContDiff ℝ 1 fun p : Point × ℝ => p.2 • p.1 := contDiff_snd.smul contDiff_fst
  have c2 : ContDiff ℝ 1 fun p : Point × ℝ => ((p.1.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst.snd
  have c1 : ContDiff ℝ 1 fun p : Point × ℝ => ((p.1.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst.fst
  exact (c2.mul (h0.comp hs)).sub (c1.mul (h1.comp hs))

/-- The derivative of the stream. -/
def streamD (y : Field ℂ) (x : Point) : Point →L[ℝ] ℂ :=
  ∫ t in (0 : ℝ)..1, (fderiv ℝ (streamG y) (x, t)).comp (ContinuousLinearMap.inl ℝ Point ℝ)

lemma hasFDerivAt_stream {y : Field ℂ} (hy : ContDiff ℝ 1 y) (x : Point) :
    HasFDerivAt (stream y) (streamD y x) x :=
  hasFDerivAt_paramC _ (contDiff_streamG hy) x

lemma continuous_streamD_integrand {y : Field ℂ} (hy : ContDiff ℝ 1 y) (x : Point) :
    Continuous fun t : ℝ =>
      (fderiv ℝ (streamG y) (x, t)).comp (ContinuousLinearMap.inl ℝ Point ℝ) :=
  (((contDiff_streamG hy).continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk continuous_id)).clm_comp continuous_const

lemma streamG_partial {y : Field ℂ} (hy : ContDiff ℝ 1 y) (x : Point) (t : ℝ) (v : Point) :
    (fderiv ℝ (streamG y) (x, t)).comp (ContinuousLinearMap.inl ℝ Point ℝ) v =
      (x.2 : ℂ) * ((t : ℂ) * fderiv ℝ (fun w => y w 0) (t • x) v) + y (t • x) 0 * (v.2 : ℂ)
        - ((x.1 : ℂ) * ((t : ℂ) * fderiv ℝ (fun w => y w 1) (t • x) v) + y (t • x) 1 * (v.1 : ℂ)) := by
  have h0 : Differentiable ℝ fun z : Point => y z 0 :=
    (contDiff_pi.mp hy 0).differentiable one_ne_zero
  have h1 : Differentiable ℝ fun z : Point => y z 1 :=
    (contDiff_pi.mp hy 1).differentiable one_ne_zero
  have hA := (((contDiff_streamG hy).differentiable one_ne_zero) (x, t)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  have hsm : HasFDerivAt (fun z : Point => t • z) (t • ContinuousLinearMap.id ℝ Point) x :=
    (hasFDerivAt_id x).const_smul t
  have hg0 := (h0 (t • x)).hasFDerivAt.comp x hsm
  have hg1 := (h1 (t • x)).hasFDerivAt.comp x hsm
  have hB := ((hasFDerivAt_ofReal_snd x).mul hg0).sub ((hasFDerivAt_ofReal_fst x).mul hg1)
  rw [hA.unique hB]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
    id_eq, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, map_smul,
    Complex.ofRealCLM_apply, Function.comp_apply, Complex.real_smul]

lemma clm_pointC (L : Point →L[ℝ] ℂ) (v : Point) :
    L v = (v.1 : ℂ) * L (axis 0) + (v.2 : ℂ) * L (axis 1) := by
  calc L v = L (v.1 • axis 0 + v.2 • axis 1) := by
        congr 1; ext <;> simp [axis]
    _ = _ := by simp [map_add, map_smul, Complex.real_smul]

lemma axis0_fst : (axis 0).1 = 1 := by simp [axis]
lemma axis0_snd : (axis 0).2 = 0 := by simp [axis]
lemma axis1_fst : (axis 1).1 = 0 := by simp [axis]
lemma axis1_snd : (axis 1).2 = 1 := by simp [axis]

/-- `∂₁ stream = y₀` everywhere. -/
theorem stream_partial1 {y : Field ℂ} (hy : ContDiff ℝ 1 y) (hdiv : Sol y) (x : Point) :
    partialD 1 (stream y) x = y x 0 := by
  have h0 : Differentiable ℝ fun z : Point => y z 0 :=
    (contDiff_pi.mp hy 0).differentiable one_ne_zero
  unfold partialD
  rw [(hasFDerivAt_stream hy x).fderiv, streamD, ContinuousLinearMap.intervalIntegral_apply
    ((continuous_streamD_integrand hy x).intervalIntegrable 0 1)]
  have key : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s : ℂ) * y (s • x) 0)
      ((fderiv ℝ (streamG y) (x, t)).comp (ContinuousLinearMap.inl ℝ Point ℝ) (axis 1)) t := by
    intro t _
    have hl : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have hg := (h0 (t • x)).hasFDerivAt.comp_hasDerivAt t hl
    refine ((hasDerivAt_id t).ofReal_comp.mul hg).congr_deriv ?_
    have hd := hdiv (t • x)
    unfold partialD at hd
    simp only [Function.comp_apply]
    rw [streamG_partial hy, clm_pointC (fderiv ℝ (fun w => y w 0) (t • x)) x, axis1_fst, axis1_snd]
    simp only [id_eq, Complex.ofReal_one, Complex.ofReal_zero]
    linear_combination ((t : ℂ) * (x.1 : ℂ)) * hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key
    (((continuous_streamD_integrand hy x).clm_apply continuous_const).intervalIntegrable 0 1)]
  simp

/-- `∂₀ stream = -y₁` everywhere. -/
theorem stream_partial0 {y : Field ℂ} (hy : ContDiff ℝ 1 y) (hdiv : Sol y) (x : Point) :
    partialD 0 (stream y) x = -y x 1 := by
  have h1 : Differentiable ℝ fun z : Point => y z 1 :=
    (contDiff_pi.mp hy 1).differentiable one_ne_zero
  unfold partialD
  rw [(hasFDerivAt_stream hy x).fderiv, streamD, ContinuousLinearMap.intervalIntegral_apply
    ((continuous_streamD_integrand hy x).intervalIntegrable 0 1)]
  have key : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => -((s : ℂ) * y (s • x) 1))
      ((fderiv ℝ (streamG y) (x, t)).comp (ContinuousLinearMap.inl ℝ Point ℝ) (axis 0)) t := by
    intro t _
    have hl : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have hg := (h1 (t • x)).hasFDerivAt.comp_hasDerivAt t hl
    refine (((hasDerivAt_id t).ofReal_comp.mul hg).neg).congr_deriv ?_
    have hd := hdiv (t • x)
    unfold partialD at hd
    simp only [Function.comp_apply]
    rw [streamG_partial hy, clm_pointC (fderiv ℝ (fun w => y w 1) (t • x)) x, axis0_fst, axis0_snd]
    simp only [id_eq, Complex.ofReal_one, Complex.ofReal_zero]
    linear_combination (-((t : ℂ) * (x.2 : ℂ))) * hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key
    (((continuous_streamD_integrand hy x).clm_apply continuous_const).intervalIntegrable 0 1)]
  simp

/-- The linear map z ↦ (v ↦ v₂ z₀ − v₁ z₁). -/
def LmatL : (Idx → ℂ) →ₗ[ℝ] (Point →L[ℝ] ℂ) where
  toFun z := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (z 0) -
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (z 1)
  map_add' a b := by
    ext <;> simp [smul_add] <;> ring
  map_smul' c a := by
    ext <;> simp [smul_sub]

/-- `LmatL` as a continuous linear map. -/
def Lmat : (Idx → ℂ) →L[ℝ] (Point →L[ℝ] ℂ) := LinearMap.toContinuousLinearMap LmatL

lemma fderiv_stream {y : Field ℂ} (hy : ContDiff ℝ 1 y) (hdiv : Sol y) (x : Point) :
    fderiv ℝ (stream y) x = Lmat (y x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have e1 := stream_partial1 hy hdiv x
  have e0 := stream_partial0 hy hdiv x
  unfold partialD at e1 e0
  rw [clm_pointC (fderiv ℝ (stream y) x) v, e1, e0]
  simp only [Lmat, LinearMap.coe_toContinuousLinearMap', LmatL, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', Complex.real_smul]
  ring

/-- **The stream of a smooth divergence-free field is smooth.** -/
theorem contDiff_stream {y : Field ℂ} (hy : ContDiff ℝ ∞ y) (hdiv : Sol y) :
    ContDiff ℝ ∞ (stream y) := by
  have hy1 : ContDiff ℝ 1 y := hy.of_le (by simp)
  rw [contDiff_infty_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_stream hy1 x).differentiableAt, ?_⟩
  have : fderiv ℝ (stream y) = fun x => Lmat (y x) := funext (fderiv_stream hy1 hdiv)
  rw [this]
  exact Lmat.contDiff.comp hy

#print axioms contDiff_stream
#print axioms stream_partial0
#print axioms stream_partial1

end Karman.Wake.ZDens
