import Karman.Statement
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A locally integrable function on the plane with zero weak gradient is a.e. constant

Step 3 of `../notes/lean/z-density-spec.md` (lead, 19 Dec 2026). Route: mollify. For a bump ρ the convolution
ρ ⋆ U is smooth, its derivative in the direction `axis i` is ∫ ∂ᵢρ(t) U(x − t) dt = −∫ ∂ᵢη(y) U(y) dy with
η = ρ(x − ·), which vanishes by hypothesis; so ρ ⋆ U is constant, and ρ ⋆ U → U a.e. as the bump shrinks.
Designs compared: (i) rejected, write every g ∈ C_c^∞ with ∫g = 0 as a divergence of a C_c^∞ field and use the
fundamental lemma (parametric integrals with variable endpoints, compact support by a flux argument); (ii) adopted,
mollification with Mathlib's convolution derivative and its a.e. convergence (no new analysis).
-/

noncomputable section
namespace Karman.Wake.ZDens
open MeasureTheory Filter Set
open scoped Topology Convolution ContDiff

/-- Derivative of `y ↦ ρ (x - y)`. -/
lemma partialD_comp_sub {ρ : Point → ℝ} (hρ : Differentiable ℝ ρ) (x : Point) (i : Idx) (y : Point) :
    partialD i (fun y => ρ (x - y)) y = -partialD i ρ (x - y) := by
  have h : HasFDerivAt (fun y => ρ (x - y)) ((fderiv ℝ ρ (x - y)).comp (-ContinuousLinearMap.id ℝ Point)) y := by
    have hs : HasFDerivAt (fun y : Point => x - y) (-ContinuousLinearMap.id ℝ Point) y :=
      (hasFDerivAt_id y).const_sub x
    exact (hρ (x - y)).hasFDerivAt.comp y hs
  simp [partialD, h.fderiv]

/-- A continuous linear functional on the plane vanishing on both axes is zero. -/
lemma clm_eq_zero_of_axis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Point →L[ℝ] F)
    (h : ∀ i, A (axis i) = 0) : A = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • axis 0 + v.2 • axis 1 := by
    simp [axis]
  rw [hv, map_add, map_smul, map_smul, h 0, h 1]
  simp

variable {U : Point → ℂ}

local instance isAddHaar_pt : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Scalar multiplication ℝ × ℂ → ℂ as a bilinear map. -/
abbrev Ls : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ

/-- The mollified function has zero derivative. -/
lemma fderiv_conv_eq_zero (hU : LocallyIntegrable U volume)
    (h : ∀ (i : Idx) (η : Point → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ y, partialD i η y • U y = 0)
    (ρ : ContDiffBump (0 : Point)) (x : Point) :
    HasFDerivAt (𝕜 := ℝ) (ρ.normed volume ⋆[Ls, volume] U) (0 : Point →L[ℝ] ℂ) x := by
  set f := ρ.normed volume
  have hf : ContDiff ℝ ∞ f := ρ.contDiff_normed
  have hcf : HasCompactSupport f := ρ.hasCompactSupport_normed
  have hd := hcf.hasFDerivAt_convolution_left Ls (hf.of_le (by simp)) hU x
  set L' := Ls.precompL Point
  suffices hz : (fderiv ℝ f ⋆[L', volume] U) x = 0 by rw [hz] at hd; exact hd
  have hint : Integrable (fun t => L' (fderiv ℝ f t) (U (x - t))) volume := by
    have := (hcf.fderiv ℝ).convolutionExists_left L' (hf.continuous_fderiv (by simp)) hU x
    exact this
  apply clm_eq_zero_of_axis
  intro i
  rw [convolution_def, ContinuousLinearMap.integral_apply hint]
  have e1 : ∀ t, (L' (fderiv ℝ f t) (U (x - t))) (axis i) = partialD i f t • U (x - t) := fun t => rfl
  simp_rw [e1]
  have e2 : (∫ t, partialD i f t • U (x - t)) = ∫ y, partialD i f (x - y) • U y := by
    rw [← integral_sub_left_eq_self (fun y => partialD i f (x - y) • U y) volume x]
    simp
  rw [e2]
  have hη : ContDiff ℝ ∞ (fun y => f (x - y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hcη : HasCompactSupport (fun y => f (x - y)) := by
    have := hcf.comp_homeomorph (Homeomorph.subLeft x)
    exact this
  have h0 := h i _ hη hcη
  simp_rw [partialD_comp_sub (hf.differentiable (by simp)) x i, neg_smul] at h0
  rw [integral_neg, neg_eq_zero] at h0
  exact h0

/-- **Zero weak gradient on the plane ⇒ a.e. constant.** -/
theorem ae_const_of_weak_grad_zero (hU : LocallyIntegrable U volume)
    (h : ∀ (i : Idx) (η : Point → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ y, partialD i η y • U y = 0) :
    ∃ c : ℂ, U =ᵐ[volume] fun _ => c := by
  -- shrinking bumps with rOut = 2 rIn
  let φ : ℕ → ContDiffBump (0 : Point) := fun n =>
    ⟨1 / (n + 1), 2 / (n + 1), by positivity, by
      have : (0 : ℝ) < n + 1 := by positivity
      rw [div_lt_div_iff_of_pos_right this]; norm_num⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [φ]; rw [mul_one_div]
  have h'φ : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n => by simp only [φ]; rw [mul_one_div]
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) hφ h'φ hU
  -- each mollification is constant
  have hconst : ∀ n (x y : Point),
      ((φ n).normed volume ⋆[Ls, volume] U) x =
        ((φ n).normed volume ⋆[Ls, volume] U) y := fun n =>
    is_const_of_fderiv_eq_zero (fun z => (fderiv_conv_eq_zero hU h (φ n) z).differentiableAt)
      (fun z => (fderiv_conv_eq_zero hU h (φ n) z).fderiv)
  obtain ⟨x₀, hx₀⟩ := hae.exists
  refine ⟨U x₀, ?_⟩
  filter_upwards [hae] with x hx
  have hx' : Tendsto (fun n => ((φ n).normed volume ⋆[Ls, volume] U) x₀) atTop
      (𝓝 (U x)) := by
    simpa [hconst _ x₀ x] using hx
  exact tendsto_nhds_unique hx' hx₀

#print axioms ae_const_of_weak_grad_zero

end Karman.Wake.ZDens
