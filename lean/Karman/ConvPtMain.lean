import Karman.ConvPtAlg
import Karman.ConvPtBase
import Karman.ConvPtTrial
import Karman.ConvCartLip

/-! # The pointwise identities (P) and (P†) of `ConvCart`, a.e. on Ω

For any `b` equal to `transportField l` on the open set `Ω ∩ baseOpen l` (pointwise there), and any trial `V`
(`trialSol A k n`), at every point of Ω that lies in `baseOpen l`, off the axis, where the base stream is C²
(off the lines of `MatchedTame2`) and where the derivative of the planar trial stream is differentiable
(`goodPt`, a.e. by `ae_goodPt`):

* `direct_pt` (P): `√κ velFn(convP (fieldAt l) false 0 …) x j = λ_c (Σᵢ ∂ᵢ(bᵢV_j + Vᵢb_j) − ∂_j(b·V))(x)`;
* `adjoint_pt` (P†): `curlFn(convP (fieldAt l) true 0 …) x = φ(x)`, `φ = λ_c (b₀V₁ − b₁V₀)`, and
  `√κ velFn(…) x j = ∓∂_{1−j} φ + ∂_j(λ_c b·V) − λ_c Σᵢ bᵢ(∂ᵢV_j + ∂_jVᵢ)`.

`convP_direct_ae`, `convP_adjoint_ae`: the two clauses of `ConvZeroData` in exactly the packaged form.
`lip_phi`: `φ` is Lipschitz on the plane when the components of `b` are bounded and Lipschitz.
-/

noncomputable section
namespace Karman.Wake
namespace ConvPt
open MeasureTheory Set Filter Topology
open Karman.Wake.BaseBound Karman.Wake.Stress
open scoped ComplexConjugate Real NNReal

/-! ## 1. The log-polar point of `x` -/

/-- The sign of the half plane of `x`, read from its principal logarithm. -/
def sgnR (x : Point) : ℝ := if (lp x).im < 0 then -1 else 1

lemma sgnR_pm (x : Point) : sgnR x = 1 ∨ sgnR x = -1 := by
  unfold sgnR; split_ifs <;> simp

lemma sgnR_mul_abs (x : Point) : sgnR x * |(lp x).im| = (lp x).im := by
  unfold sgnR
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.1 h)]; ring

lemma sgnIm_lp (x : Point) : sgnIm (lp x) = ((sgnR x : ℝ) : ℂ) := by
  unfold sgnIm sgnR; split_ifs <;> simp

lemma ef_lp {x : Point} (hz : toC x ≠ 0) : ef (lp x).re (lp x).im = x := by
  apply toC.injective
  rw [toC_ef, Stress.lp, Complex.exp_log hz]

lemma lp_im_ne {x : Point} (hy : x.2 ≠ 0) : (lp x).im ≠ 0 := by
  rw [Stress.lp, Complex.log_im]
  intro h
  exact hy (by rw [← toC_im x]; exact (Complex.arg_eq_zero_iff.1 h).2)

lemma abs_lp_im_lt {x : Point} (hy : x.2 ≠ 0) : |(lp x).im| < π := by
  rw [Stress.lp, Complex.log_im]
  exact abs_lt.2 ⟨Complex.neg_pi_lt_arg _,
    Complex.arg_lt_pi_iff.2 (Or.inr (by rw [toC_im]; exact hy))⟩

lemma radius_pos_of_mem {x : Point} (hx : x ∈ Ω) : 0 < radius x := lt_trans one_pos hx

lemma lp_re_eq (x : Point) : (lp x).re = Real.log (radius x) := by
  rw [Stress.lp, Complex.log_re, norm_toC]

lemma rr (x : Point) : radius x * radius x = x.1 ^ 2 + x.2 ^ 2 :=
  Real.mul_self_sqrt (by positivity)

lemma exp_neg_two_lp {x : Point} (hx : x ∈ Ω) :
    Real.exp (-2 * (lp x).re) = (x.1 ^ 2 + x.2 ^ 2)⁻¹ := by
  have hr := radius_pos_of_mem hx
  rw [lp_re_eq, show -2 * Real.log (radius x) = -Real.log (radius x) + -Real.log (radius x) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log hr, ← rr, mul_inv]

lemma exp_neg_lp {x : Point} (hx : x ∈ Ω) :
    Real.exp (-(lp x).re) = radius x / (x.1 ^ 2 + x.2 ^ 2) := by
  have hr := radius_pos_of_mem hx
  rw [lp_re_eq, Real.exp_neg, Real.exp_log hr, ← rr, eq_div_iff (mul_ne_zero hr.ne' hr.ne'),
    inv_mul_cancel_left₀ hr.ne']

lemma inv_re' (x : Point) : (toC x)⁻¹.re = x.1 / (x.1 ^ 2 + x.2 ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply, toC_re, toC_im]; ring

lemma inv_im' (x : Point) : (toC x)⁻¹.im = -x.2 / (x.1 ^ 2 + x.2 ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply, toC_re, toC_im]; ring

/-! ## 2. Coordinates of linear and bilinear maps -/

section Coord
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma clm_rot (L : Point →L[ℝ] E) (p : Point) : L (rotL p) = (-p.2) • L (axis 0) + p.1 • L (axis 1) := by
  rw [clm_pt L (rotL p), rotL_apply]

lemma bil (B : Point →L[ℝ] Point →L[ℝ] E) (p q : Point) :
    B p q = p.1 • (q.1 • B (axis 0) (axis 0) + q.2 • B (axis 0) (axis 1)) +
      p.2 • (q.1 • B (axis 1) (axis 0) + q.2 • B (axis 1) (axis 1)) := by
  rw [clm_pt B p, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, clm_pt (B (axis 0)) q, clm_pt (B (axis 1)) q]

lemma bil_rot (B : Point →L[ℝ] Point →L[ℝ] E) (p : Point) :
    B (rotL p) (rotL p) = (-p.2) • ((-p.2) • B (axis 0) (axis 0) + p.1 • B (axis 0) (axis 1)) +
      p.1 • ((-p.2) • B (axis 1) (axis 0) + p.1 • B (axis 1) (axis 1)) := by
  rw [bil B (rotL p) (rotL p), rotL_apply]

end Coord

/-! ## 3. The flat values at `(log r, |θ|)` -/

lemma fieldAt_two (l ξ θ : ℝ) : fieldAt l 2 ξ θ = ((Real.exp (-2 * ξ) * baseXi l ξ θ : ℝ) : ℂ) := by
  simp [fieldAt, baseFieldAt]
lemma fieldAt_three (l ξ θ : ℝ) : fieldAt l 3 ξ θ = ((Real.exp (-2 * ξ) * baseTh l ξ θ : ℝ) : ℂ) := by
  simp [fieldAt, baseFieldAt]
lemma fieldAt_four (l ξ θ : ℝ) : fieldAt l 4 ξ θ = ((Real.exp (-2 * ξ) * baseLap l ξ θ : ℝ) : ℂ) := by
  simp [fieldAt, baseFieldAt]
lemma fieldAt_five (l ξ θ : ℝ) : fieldAt l 5 ξ θ = ((Real.exp (-ξ) * baseXi l ξ θ : ℝ) : ℂ) := by
  simp [fieldAt, baseFieldAt]
lemma fieldAt_six (l ξ θ : ℝ) : fieldAt l 6 ξ θ = ((Real.exp (-ξ) * baseTh l ξ θ : ℝ) : ℂ) := by
  simp [fieldAt, baseFieldAt]

theorem base_vals {l : ℝ} {x : Point} (hx : x ∈ Ω) (hy : x.2 ≠ 0) (hC : ContDiffAt ℝ 2 (baseStream l) x) :
    baseXi l (lp x).re |(lp x).im| = sgnR x * fderiv ℝ (baseStream l) x x ∧
    baseTh l (lp x).re |(lp x).im| = fderiv ℝ (baseStream l) x (rotL x) ∧
    baseLap l (lp x).re |(lp x).im| = sgnR x * (fderiv ℝ (fderiv ℝ (baseStream l)) x x x +
      fderiv ℝ (fderiv ℝ (baseStream l)) x (rotL x) (rotL x)) := by
  have hz : toC x ≠ 0 := StreamHyp.toC_ne_zero_of_mem hx
  have hσ := sgnR_pm x
  have hef : ef (lp x).re (sgnR x * |(lp x).im|) = x := by rw [sgnR_mul_abs]; exact ef_lp hz
  obtain ⟨hev, h2, -⟩ := of_contDiffAt_two hC
  have h0 : 0 < |(lp x).im| := abs_pos.2 (lp_im_ne hy)
  have hπ := abs_lp_im_lt hy
  have hsin : Real.sin |(lp x).im| ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have hd : DifferentiableAt ℝ (baseStream l) (ef (lp x).re (sgnR x * |(lp x).im|)) := by
    rw [hef]; exact hev.self_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [baseXi_jet l hσ hsin hd, hef]
  · rw [baseTh_jet l hσ h0 hπ hd, hef]
  · rw [baseLap_jet l hσ (ξ := (lp x).re) h0 hπ (by rw [hef]; exact hev) (by rw [hef]; exact h2), hef]

lemma trialSol_val' (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) :
    (trialSol A k n).val = curlOf c2 (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0)) := rfl

theorem trial_vals {A : TrialData.TrialArchive} {k : Fin 2} {n : Fin 6} {x : Point} (hx : x ∈ Ω)
    (hd : DifferentiableAt ℝ (fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0))) x) :
    trialDx A k n (lp x).re |(lp x).im| =
      fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0)) x x ∧
    trialDt A k n (lp x).re |(lp x).im| =
      sgnR x * fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0)) x (rotL x) ∧
    trialLap A k n (lp x).re |(lp x).im| =
      fderiv ℝ (fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0))) x x x +
      fderiv ℝ (fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0))) x (rotL x) (rotL x) := by
  have hz : toC x ≠ 0 := StreamHyp.toC_ne_zero_of_mem hx
  have hef := ef_lp hz
  have hw : lp x = ((lp x).re : ℂ) + ((lp x).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
  have hpt : pt (lp x).re |(lp x).im| = halfPt (lp x) := rfl
  have he := trialPsi_even (A.coeff k n)
  obtain ⟨j1, j2, j3⟩ := trial_jets (trial_streamHyp (A.coeff k n)) (s0 := (lp x).re)
    (t0 := (lp x).im) (by rw [hef]; exact hd)
  rw [← hw, hef] at j1 j2 j3
  refine ⟨?_, ?_, ?_⟩
  · rw [trialDx, hpt, dξ_halfPt he, j1]
  · have h1 := dθ_halfPt he (lp x)
    rw [sgnIm_lp, j2] at h1
    rw [trialDt, hpt]
    have hs2 : ((sgnR x : ℝ) : ℂ) * ((sgnR x : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, sigma_mul_self (sgnR_pm x), Complex.ofReal_one]
    linear_combination ((sgnR x : ℝ) : ℂ) * h1 -
      dθ (trialPsi (A.coeff k n)) (halfPt (lp x)) * hs2
  · rw [trialLap, hpt, lapLP_halfPt he, j3]

/-! ## 4. Cartesian derivatives of `b`, `V` and their products -/

lemma transport_on {l : ℝ} {y : Point} (hy : y ∈ baseOpen l) :
    transportField l y 0 = fderiv ℝ (baseStream l) y (axis 1) ∧
    transportField l y 1 = -fderiv ℝ (baseStream l) y (axis 0) := by
  refine ⟨?_, ?_⟩ <;> simp [transportField, baseField_apply, hy, baseFlow, e₁, axis]

theorem b_jets {l : ℝ} {b : Point → Idx → ℝ}
    (hb : ∀ y ∈ Ω ∩ baseOpen l, ∀ i, b y i = transportField l y i) {x : Point}
    (hxU : x ∈ Ω ∩ baseOpen l) (h2 : DifferentiableAt ℝ (fderiv ℝ (baseStream l)) x) :
    HasFDerivAt (fun y => b y 0) ((fderiv ℝ (fderiv ℝ (baseStream l)) x).flip (axis 1)) x ∧
    HasFDerivAt (fun y => b y 1) (-(fderiv ℝ (fderiv ℝ (baseStream l)) x).flip (axis 0)) x ∧
    b x 0 = fderiv ℝ (baseStream l) x (axis 1) ∧ b x 1 = -fderiv ℝ (baseStream l) x (axis 0) := by
  have hU : Ω ∩ baseOpen l ∈ 𝓝 x := (VK.isOpen_Ω.inter (isOpen_baseOpen l)).mem_nhds hxU
  have e0 : (fun y => b y 0) =ᶠ[𝓝 x] fun y => fderiv ℝ (baseStream l) y (axis 1) := by
    filter_upwards [hU] with y hy
    rw [hb y hy 0]; exact (transport_on hy.2).1
  have e1 : (fun y => b y 1) =ᶠ[𝓝 x] fun y => -fderiv ℝ (baseStream l) y (axis 0) := by
    filter_upwards [hU] with y hy
    rw [hb y hy 1]; exact (transport_on hy.2).2
  exact ⟨(hasFDerivAt_fderiv_apply h2 (axis 1)).congr_of_eventuallyEq e0,
    (hasFDerivAt_fderiv_apply h2 (axis 0)).neg.congr_of_eventuallyEq e1,
    e0.self_of_nhds, e1.self_of_nhds⟩

theorem v_jets {Ψ : ℂ → ℂ} {c₀ : ℂ} {x : Point}
    (hd : DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) x) :
    HasFDerivAt (fun y => curlOf c2 (liftStream Ψ c₀) y 0)
      (c2 • (fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) x).flip (axis 1)) x ∧
    HasFDerivAt (fun y => curlOf c2 (liftStream Ψ c₀) y 1)
      (c2 • -(fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) x).flip (axis 0)) x := by
  constructor
  · have h := (hasFDerivAt_fderiv_apply hd (axis 1)).const_mul c2
    have e : (fun y => curlOf c2 (liftStream Ψ c₀) y 0) =
        fun y => c2 * fderiv ℝ (liftStream Ψ c₀) y (axis 1) := by
      funext y; simp [curlOf]
    rw [e]; exact h
  · have h := (hasFDerivAt_fderiv_apply hd (axis 0)).neg.const_mul c2
    have e : (fun y => curlOf c2 (liftStream Ψ c₀) y 1) =
        fun y => c2 * -fderiv ℝ (liftStream Ψ c₀) y (axis 0) := by
      funext y; simp [curlOf]
    rw [e]; exact h

lemma partialD_G {f1 g1 f2 g2 : Point → ℂ} {F1 G1 F2 G2 : Point →L[ℝ] ℂ} {x : Point}
    (h1 : HasFDerivAt f1 F1 x) (h2 : HasFDerivAt g1 G1 x) (h3 : HasFDerivAt f2 F2 x)
    (h4 : HasFDerivAt g2 G2 x) (i : Idx) :
    partialD i (fun y => f1 y * g1 y + f2 y * g2 y) x =
      f1 x * G1 (axis i) + g1 x * F1 (axis i) + (f2 x * G2 (axis i) + g2 x * F2 (axis i)) := by
  have h : HasFDerivAt (fun y => f1 y * g1 y + f2 y * g2 y) _ x := (h1.mul h2).add (h3.mul h4)
  rw [partialD_of_hasFDerivAt h]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

lemma partialD_phi {f1 g1 f2 g2 : Point → ℂ} {F1 G1 F2 G2 : Point →L[ℝ] ℂ} {x : Point}
    (h1 : HasFDerivAt f1 F1 x) (h2 : HasFDerivAt g1 G1 x) (h3 : HasFDerivAt f2 F2 x)
    (h4 : HasFDerivAt g2 G2 x) (c : ℂ) (i : Idx) :
    partialD i (fun y => c * (f1 y * g1 y - f2 y * g2 y)) x =
      c * (f1 x * G1 (axis i) + g1 x * F1 (axis i) - (f2 x * G2 (axis i) + g2 x * F2 (axis i))) := by
  have h : HasFDerivAt (fun y => c * (f1 y * g1 y - f2 y * g2 y)) _ x :=
    ((h1.mul h2).sub (h3.mul h4)).const_mul c
  rw [partialD_of_hasFDerivAt h]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

lemma sum_two_fun (f g : Idx → Point → ℂ) :
    (fun y => ∑ i : Idx, f i y * g i y) = fun y => f 0 y * g 0 y + f 1 y * g 1 y := by
  funext y; simp [Fin.sum_univ_two]

/-! ## 5. The flat convection triples at `x` -/

lemma velFn_direct (P : ℕ → ℝ → ℝ → ℂ) (L Dx Dt : ℝ → ℝ → ℂ) (x : Point) :
    velFn (convP P false 0 L Dx Dt) x 0 =
      c2 * (-(((toC x)⁻¹.im : ℝ) : ℂ) * (cc * (P 3 (lp x).re |(lp x).im| * L (lp x).re |(lp x).im| +
          P 4 (lp x).re |(lp x).im| * Dt (lp x).re |(lp x).im|)) +
        (((toC x)⁻¹.re : ℝ) : ℂ) * (sgnIm (lp x) * (-cc * (P 2 (lp x).re |(lp x).im| *
          L (lp x).re |(lp x).im| + P 4 (lp x).re |(lp x).im| * Dx (lp x).re |(lp x).im|)))) ∧
    velFn (convP P false 0 L Dx Dt) x 1 =
      -c2 * ((((toC x)⁻¹.re : ℝ) : ℂ) * (cc * (P 3 (lp x).re |(lp x).im| * L (lp x).re |(lp x).im| +
          P 4 (lp x).re |(lp x).im| * Dt (lp x).re |(lp x).im|)) +
        (((toC x)⁻¹.im : ℝ) : ℂ) * (sgnIm (lp x) * (-cc * (P 2 (lp x).re |(lp x).im| *
          L (lp x).re |(lp x).im| + P 4 (lp x).re |(lp x).im| * Dx (lp x).re |(lp x).im|)))) := by
  constructor <;> simp [velFn, atHalf, convP, convOf]

lemma velFn_adjoint (P : ℕ → ℝ → ℝ → ℂ) (L Dx Dt : ℝ → ℝ → ℂ) (x : Point) :
    curlFn (convP P true 0 L Dx Dt) x = -c2 * ((‖toC x‖⁻¹ : ℝ) : ℂ) *
      ((LC : ℂ) * (P 6 (lp x).re |(lp x).im| * Dx (lp x).re |(lp x).im| -
        P 5 (lp x).re |(lp x).im| * Dt (lp x).re |(lp x).im|)) ∧
    velFn (convP P true 0 L Dx Dt) x 0 =
      c2 * (-(((toC x)⁻¹.im : ℝ) : ℂ) * (-cc * P 4 (lp x).re |(lp x).im| * Dt (lp x).re |(lp x).im|) +
        (((toC x)⁻¹.re : ℝ) : ℂ) * (sgnIm (lp x) *
          (cc * P 4 (lp x).re |(lp x).im| * Dx (lp x).re |(lp x).im|))) ∧
    velFn (convP P true 0 L Dx Dt) x 1 =
      -c2 * ((((toC x)⁻¹.re : ℝ) : ℂ) * (-cc * P 4 (lp x).re |(lp x).im| * Dt (lp x).re |(lp x).im|) +
        (((toC x)⁻¹.im : ℝ) : ℂ) * (sgnIm (lp x) *
          (cc * P 4 (lp x).re |(lp x).im| * Dx (lp x).re |(lp x).im|))) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [curlFn, velFn, atHalf, convP, convOf]

/-! ## 6. The good points and the two pointwise identities -/

/-- The points where (P) and (P†) are proved: in Ω and `baseOpen l`, off the axis, the base stream C², the
derivative of the planar trial stream differentiable. -/
abbrev goodPt (l : ℝ) (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) (x : Point) : Prop :=
  x ∈ Ω ∧ x ∈ baseOpen l ∧ x.2 ≠ 0 ∧ ContDiffAt ℝ 2 (baseStream l) x ∧
    DifferentiableAt ℝ (fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0))) x

/-- Everything `alg_core` needs at a good point, packaged. -/
theorem core_at {l : ℝ} {A : TrialData.TrialArchive} {k : Fin 2} {n : Fin 6} {b : Point → Idx → ℝ}
    (hb : ∀ y ∈ Ω ∩ baseOpen l, ∀ i, b y i = transportField l y i) {x : Point}
    (hg : goodPt l A k n x) :
    ∃ (B0 B1 W0 W1 : Point →L[ℝ] ℂ),
      HasFDerivAt (fun y => (b y 0 : ℂ)) B0 x ∧ HasFDerivAt (fun y => (b y 1 : ℂ)) B1 x ∧
      HasFDerivAt (fun y => (trialSol A k n).val y 0) W0 x ∧
      HasFDerivAt (fun y => (trialSol A k n).val y 1) W1 x ∧
      let ξ := (lp x).re
      let θ := |(lp x).im|
      let X1 : ℂ := (x.1 : ℂ)
      let X2 : ℂ := (x.2 : ℂ)
      let σ : ℂ := ((sgnR x : ℝ) : ℂ)
      let A0 : ℂ := ((fderiv ℝ (baseStream l) x (axis 0) : ℝ) : ℂ)
      let A1 : ℂ := ((fderiv ℝ (baseStream l) x (axis 1) : ℝ) : ℂ)
      let H00 : ℂ := ((fderiv ℝ (fderiv ℝ (baseStream l)) x (axis 0) (axis 0) : ℝ) : ℂ)
      let H01 : ℂ := ((fderiv ℝ (fderiv ℝ (baseStream l)) x (axis 0) (axis 1) : ℝ) : ℂ)
      let H11 : ℂ := ((fderiv ℝ (fderiv ℝ (baseStream l)) x (axis 1) (axis 1) : ℝ) : ℂ)
      let ls := liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0)
      let a0 : ℂ := fderiv ℝ ls x (axis 0)
      let a1 : ℂ := fderiv ℝ ls x (axis 1)
      let K00 : ℂ := fderiv ℝ (fderiv ℝ ls) x (axis 0) (axis 0)
      let K01 : ℂ := fderiv ℝ (fderiv ℝ ls) x (axis 0) (axis 1)
      let K11 : ℂ := fderiv ℝ (fderiv ℝ ls) x (axis 1) (axis 1)
      X1 ^ 2 + X2 ^ 2 ≠ 0 ∧ ((radius x : ℝ) : ℂ) ≠ 0 ∧ (σ = 1 ∨ σ = -1) ∧
      fieldAt l 2 ξ θ = (X1 ^ 2 + X2 ^ 2)⁻¹ * (σ * (X1 * A0 + X2 * A1)) ∧
      fieldAt l 3 ξ θ = (X1 ^ 2 + X2 ^ 2)⁻¹ * (-X2 * A0 + X1 * A1) ∧
      fieldAt l 4 ξ θ = (X1 ^ 2 + X2 ^ 2)⁻¹ * (σ * ((X1 * X1 * H00 + X1 * X2 * H01 + X2 * X1 * H01 +
        X2 * X2 * H11) + (X2 * X2 * H00 + -X2 * X1 * H01 + X1 * -X2 * H01 + X1 * X1 * H11))) ∧
      fieldAt l 5 ξ θ = ((radius x : ℝ) : ℂ) / (X1 ^ 2 + X2 ^ 2) * (σ * (X1 * A0 + X2 * A1)) ∧
      fieldAt l 6 ξ θ = ((radius x : ℝ) : ℂ) / (X1 ^ 2 + X2 ^ 2) * (-X2 * A0 + X1 * A1) ∧
      trialDx A k n ξ θ = X1 * a0 + X2 * a1 ∧ trialDt A k n ξ θ = σ * (-X2 * a0 + X1 * a1) ∧
      trialLap A k n ξ θ = (X1 * X1 * K00 + X1 * X2 * K01 + X2 * X1 * K01 + X2 * X2 * K11) +
        (X2 * X2 * K00 + -X2 * X1 * K01 + X1 * -X2 * K01 + X1 * X1 * K11) ∧
      (b x 0 : ℂ) = A1 ∧ (b x 1 : ℂ) = -A0 ∧ (trialSol A k n).val x 0 = c2 * a1 ∧
      (trialSol A k n).val x 1 = c2 * -a0 ∧
      B0 (axis 0) = H01 ∧ B0 (axis 1) = H11 ∧ B1 (axis 0) = -H00 ∧ B1 (axis 1) = -H01 ∧
      W0 (axis 0) = c2 * K01 ∧ W0 (axis 1) = c2 * K11 ∧ W1 (axis 0) = c2 * -K00 ∧
      W1 (axis 1) = c2 * -K01 := by
  obtain ⟨hx, hxo, hy, hC, hd⟩ := hg
  obtain ⟨-, h2, hsP⟩ := of_contDiffAt_two hC
  obtain ⟨hb0, hb1, vb0, vb1⟩ := b_jets hb ⟨hx, hxo⟩ h2
  obtain ⟨hv0, hv1⟩ := v_jets hd
  have hsL : ∀ v w, fderiv ℝ (fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0))) x v w =
      fderiv ℝ (fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0))) x w v :=
    second_derivative_symmetric
      (fun y => ((trial_streamHyp (A.coeff k n)).differentiable_liftStream y).hasFDerivAt)
      hd.hasFDerivAt
  obtain ⟨fx, ft, fl⟩ := base_vals hx hy hC
  obtain ⟨tx, tt, tl⟩ := trial_vals (k := k) (n := n) (A := A) hx hd
  have hN : (0 : ℝ) < x.1 ^ 2 + x.2 ^ 2 := by
    rw [← rr]; exact mul_pos (radius_pos_of_mem hx) (radius_pos_of_mem hx)
  have hv0' : HasFDerivAt (fun y => (trialSol A k n).val y 0) _ x := hv0
  have hv1' : HasFDerivAt (fun y => (trialSol A k n).val y 1) _ x := hv1
  have hc0 : HasFDerivAt (fun y => ((b y 0 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ (baseStream l)) x).flip (axis 1))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hb0
  have hc1 : HasFDerivAt (fun y => ((b y 1 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (-(fderiv ℝ (fderiv ℝ (baseStream l)) x).flip (axis 0))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hb1
  refine ⟨_, _, _, _, hc0, hc1, hv0', hv1', ?_⟩
  dsimp only
  refine ⟨by exact_mod_cast hN.ne', by exact_mod_cast (radius_pos_of_mem hx).ne', ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases sgnR_pm x with h | h <;> simp [h]
  · rw [fieldAt_two, fx, exp_neg_two_lp hx, clm_pt (fderiv ℝ (baseStream l) x) x]
    simp only [smul_eq_mul] <;> push_cast <;> ring
  · rw [fieldAt_three, ft, exp_neg_two_lp hx, clm_rot (fderiv ℝ (baseStream l) x) x]
    simp only [smul_eq_mul] <;> push_cast <;> ring
  · rw [fieldAt_four, fl, exp_neg_two_lp hx, bil (fderiv ℝ (fderiv ℝ (baseStream l)) x) x x,
      bil_rot (fderiv ℝ (fderiv ℝ (baseStream l)) x) x, hsP (axis 1) (axis 0)]
    simp only [smul_eq_mul] <;> push_cast <;> ring
  · rw [fieldAt_five, fx, exp_neg_lp hx, clm_pt (fderiv ℝ (baseStream l) x) x]
    simp only [smul_eq_mul] <;> push_cast <;> ring
  · rw [fieldAt_six, ft, exp_neg_lp hx, clm_rot (fderiv ℝ (baseStream l) x) x]
    simp only [smul_eq_mul] <;> push_cast <;> ring
  · rw [tx, clm_pt (fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0)) x) x]
    simp only [Complex.real_smul]
  · rw [tt, clm_rot (fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0)) x) x]
    simp only [Complex.real_smul] <;> push_cast <;> ring
  · rw [tl, bil (fderiv ℝ (fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0))) x) x x,
      bil_rot (fderiv ℝ (fderiv ℝ (liftStream (trialPsi (A.coeff k n)) (A.coeff k n 0))) x) x,
      hsL (axis 1) (axis 0)]
    simp only [Complex.real_smul] <;> push_cast <;> ring
  · rw [vb0]
  · rw [vb1, Complex.ofReal_neg]
  · simp [trialSol_val', curlOf]
  · simp [trialSol_val', curlOf]
  · simp
  · simp
  · simp
  · simp [hsP (axis 1) (axis 0)]
  · simp
  · simp
  · simp
  · simp [hsL (axis 1) (axis 0)]

/-- **(P), pointwise**, for the two components `j = 0, 1`. -/
theorem direct_pt {l : ℝ} {A : TrialData.TrialArchive} {k : Fin 2} {n : Fin 6} {b : Point → Idx → ℝ}
    (hb : ∀ y ∈ Ω ∩ baseOpen l, ∀ i, b y i = transportField l y i) {x : Point}
    (hg : goodPt l A k n x) :
    sk * velFn (convP (fieldAt l) false 0 (trialLap A k n) (trialDx A k n) (trialDt A k n)) x 0 =
      (LC : ℂ) * ((∑ i : Idx, partialD i (fun y => (b y i : ℂ) * (trialSol A k n).val y 0 +
          (trialSol A k n).val y i * (b y 0 : ℂ)) x) -
        partialD 0 (fun y => ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x) ∧
    sk * velFn (convP (fieldAt l) false 0 (trialLap A k n) (trialDx A k n) (trialDt A k n)) x 1 =
      (LC : ℂ) * ((∑ i : Idx, partialD i (fun y => (b y i : ℂ) * (trialSol A k n).val y 1 +
          (trialSol A k n).val y i * (b y 1 : ℂ)) x) -
        partialD 1 (fun y => ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x) := by
  obtain ⟨B0, B1, W0, W1, hB0, hB1, hW0, hW1, hN, hR, hσ, hf2, hf3, hf4, hf5, hf6, hdx, hdt, hlap,
    hβ0, hβ1, hv0, hv1, hB00, hB01, hB10, hB11, hW00, hW01, hW10, hW11⟩ := core_at hb hg
  have key := alg_core (c := c2) (LC := (LC : ℂ)) (sk := sk) (hN := hN) (hR := hR) (hσ := hσ)
    (hsk := sk_ne_zero) (hf2 := hf2) (hf3 := hf3) (hf4 := hf4) (hf5 := hf5) (hf6 := hf6)
    (hdx := hdx) (hdt := hdt) (hlap := hlap) (hβ0 := hβ0) (hβ1 := hβ1) (hv0 := hv0) (hv1 := hv1)
    (hB00 := hB00) (hB01 := hB01) (hB10 := hB10) (hB11 := hB11) (hW00 := hW00) (hW01 := hW01)
    (hW10 := hW10) (hW11 := hW11)
  obtain ⟨hvd0, hvd1⟩ := velFn_direct (fieldAt l) (trialLap A k n) (trialDx A k n) (trialDt A k n) x
  rw [inv_re', inv_im', sgnIm_lp, cc] at hvd0 hvd1
  push_cast at hvd0 hvd1
  have hHs : HasFDerivAt (fun y => ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i)
      ((b x 0 : ℂ) • W0 + (trialSol A k n).val x 0 • B0 +
        ((b x 1 : ℂ) • W1 + (trialSol A k n).val x 1 • B1)) x :=
    ((hB0.mul hW0).add (hB1.mul hW1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [Fin.sum_univ_two])
  have gh : ∀ j : Idx, partialD j (fun y => ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x =
      (b x 0 : ℂ) * W0 (axis j) + (trialSol A k n).val x 0 * B0 (axis j) +
        ((b x 1 : ℂ) * W1 (axis j) + (trialSol A k n).val x 1 * B1 (axis j)) := fun j => by
    rw [partialD_of_hasFDerivAt hHs]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have g00 := partialD_G hB0 hW0 hW0 hB0 0
  have g10 := partialD_G hB1 hW0 hW1 hB0 1
  have g01 := partialD_G hB0 hW1 hW0 hB1 0
  have g11 := partialD_G hB1 hW1 hW1 hB1 1
  have gh0 := gh 0
  have gh1 := gh 1
  simp only [Fin.sum_univ_two] at gh0 gh1 ⊢
  constructor
  · linear_combination sk * hvd0 + key.1 - (LC : ℂ) * g00 - (LC : ℂ) * g10 + (LC : ℂ) * gh0
  · linear_combination sk * hvd1 + key.2.1 - (LC : ℂ) * g01 - (LC : ℂ) * g11 + (LC : ℂ) * gh1

/-- The curl-slot representative of the adjoint triple: `φ = λ_c (b₀V₁ − b₁V₀)`. -/
def convPhi (b : Point → Idx → ℝ) (V : Field ℂ) : Point → ℂ :=
  fun y => (LC : ℂ) * ((b y 0 : ℂ) * V y 1 - (b y 1 : ℂ) * V y 0)

/-- **(P†), pointwise.** -/
theorem adjoint_pt {l : ℝ} {A : TrialData.TrialArchive} {k : Fin 2} {n : Fin 6} {b : Point → Idx → ℝ}
    (hb : ∀ y ∈ Ω ∩ baseOpen l, ∀ i, b y i = transportField l y i) {x : Point}
    (hg : goodPt l A k n x) :
    curlFn (convP (fieldAt l) true 0 (trialLap A k n) (trialDx A k n) (trialDt A k n)) x =
      convPhi b (trialSol A k n).val x ∧
    sk * velFn (convP (fieldAt l) true 0 (trialLap A k n) (trialDx A k n) (trialDt A k n)) x 0 =
      -partialD 1 (convPhi b (trialSol A k n).val) x +
        partialD 0 (fun y => (LC : ℂ) * ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x -
        (LC : ℂ) * ∑ i : Idx, (b x i : ℂ) * (partialD i (trialSol A k n).val x 0 +
          partialD 0 (trialSol A k n).val x i) ∧
    sk * velFn (convP (fieldAt l) true 0 (trialLap A k n) (trialDx A k n) (trialDt A k n)) x 1 =
      partialD 0 (convPhi b (trialSol A k n).val) x +
        partialD 1 (fun y => (LC : ℂ) * ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x -
        (LC : ℂ) * ∑ i : Idx, (b x i : ℂ) * (partialD i (trialSol A k n).val x 1 +
          partialD 1 (trialSol A k n).val x i) := by
  obtain ⟨B0, B1, W0, W1, hB0, hB1, hW0, hW1, hN, hR, hσ, hf2, hf3, hf4, hf5, hf6, hdx, hdt, hlap,
    hβ0, hβ1, hv0, hv1, hB00, hB01, hB10, hB11, hW00, hW01, hW10, hW11⟩ := core_at hb hg
  have key := alg_core (c := c2) (LC := (LC : ℂ)) (sk := sk) (hN := hN) (hR := hR) (hσ := hσ)
    (hsk := sk_ne_zero) (hf2 := hf2) (hf3 := hf3) (hf4 := hf4) (hf5 := hf5) (hf6 := hf6)
    (hdx := hdx) (hdt := hdt) (hlap := hlap) (hβ0 := hβ0) (hβ1 := hβ1) (hv0 := hv0) (hv1 := hv1)
    (hB00 := hB00) (hB01 := hB01) (hB10 := hB10) (hB11 := hB11) (hW00 := hW00) (hW01 := hW01)
    (hW10 := hW10) (hW11 := hW11)
  obtain ⟨hc, hva0, hva1⟩ :=
    velFn_adjoint (fieldAt l) (trialLap A k n) (trialDx A k n) (trialDt A k n) x
  rw [inv_re', inv_im', sgnIm_lp, cc] at hva0 hva1
  rw [norm_toC] at hc
  push_cast at hc hva0 hva1
  have hVd : DifferentiableAt ℝ (trialSol A k n).val x := by
    rw [differentiableAt_pi]
    intro j; fin_cases j
    · exact hW0.differentiableAt
    · exact hW1.differentiableAt
  have hV00 : partialD 0 (trialSol A k n).val x 0 = W0 (axis 0) := by
    rw [← VK.partialD_comp hVd]; exact partialD_of_hasFDerivAt hW0 0
  have hV10 : partialD 1 (trialSol A k n).val x 0 = W0 (axis 1) := by
    rw [← VK.partialD_comp hVd]; exact partialD_of_hasFDerivAt hW0 1
  have hV01 : partialD 0 (trialSol A k n).val x 1 = W1 (axis 0) := by
    rw [← VK.partialD_comp hVd]; exact partialD_of_hasFDerivAt hW1 0
  have hV11 : partialD 1 (trialSol A k n).val x 1 = W1 (axis 1) := by
    rw [← VK.partialD_comp hVd]; exact partialD_of_hasFDerivAt hW1 1
  have hHs : HasFDerivAt (fun y => (LC : ℂ) * ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i)
      ((LC : ℂ) • ((b x 0 : ℂ) • W0 + (trialSol A k n).val x 0 • B0 +
        ((b x 1 : ℂ) • W1 + (trialSol A k n).val x 1 • B1))) x :=
    (((hB0.mul hW0).add (hB1.mul hW1)).const_mul (LC : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [Fin.sum_univ_two])
  have hH : ∀ j : Idx, partialD j
      (fun y => (LC : ℂ) * ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x =
      (LC : ℂ) * ((b x 0 : ℂ) * W0 (axis j) + (trialSol A k n).val x 0 * B0 (axis j) +
        ((b x 1 : ℂ) * W1 (axis j) + (trialSol A k n).val x 1 * B1 (axis j))) := fun j => by
    rw [partialD_of_hasFDerivAt hHs]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hφ : ∀ i, partialD i (convPhi b (trialSol A k n).val) x =
      (LC : ℂ) * ((b x 0 : ℂ) * W1 (axis i) + (trialSol A k n).val x 1 * B0 (axis i) -
        ((b x 1 : ℂ) * W0 (axis i) + (trialSol A k n).val x 0 * B1 (axis i))) :=
    fun i => partialD_phi hB0 hW1 hB1 hW0 (LC : ℂ) i
  have hφ0 := hφ 0
  have hφ1 := hφ 1
  have hH0 := hH 0
  have hH1 := hH 1
  simp only [Fin.sum_univ_two] at hH0 hH1
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
    simp only [convPhi]
    linear_combination key.2.2.1
  · simp only [Fin.sum_univ_two]
    linear_combination sk * hva0 + key.2.2.2.1 + hφ1 - hH0 + 2 * (LC : ℂ) * (b x 0 : ℂ) * hV00 +
      (LC : ℂ) * (b x 1 : ℂ) * hV10 + (LC : ℂ) * (b x 1 : ℂ) * hV01
  · simp only [Fin.sum_univ_two]
    linear_combination sk * hva1 + key.2.2.2.2 - hφ0 - hH1 + (LC : ℂ) * (b x 0 : ℂ) * hV01 +
      (LC : ℂ) * (b x 0 : ℂ) * hV10 + 2 * (LC : ℂ) * (b x 1 : ℂ) * hV11

/-! ## 7. Almost everywhere -/

theorem ae_goodPt (l : ℝ) (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) :
    ∀ᵐ x ∂dx, goodPt l A k n x := by
  obtain ⟨K, T, C, hKT⟩ := Base.matchedTame2 l
  have hK : ∀ᵐ x ∂(volume : Measure Point), ∀ c ∈ K, radius x ≠ Real.exp c :=
    (Filter.eventually_all_finset K).2 fun c _ => by
      rw [ae_iff]; simpa using volume_radius_eq (Real.exp c)
  have hT : ∀ᵐ x ∂(volume : Measure Point), ∀ c ∈ T, polarAngle x ≠ c :=
    (Filter.eventually_all_finset T).2 fun c _ => by
      rw [ae_iff]; simpa using volume_polarAngle_eq c
  have hS : ∀ᵐ x ∂(volume : Measure Point), x ∈ baseOpen l := by
    rw [ae_iff]; exact volume_baseSeam l
  have hY : ∀ᵐ x ∂(volume : Measure Point), x.2 ≠ 0 := by
    rw [ae_iff]; simpa using volume_snd_eq_zero
  have hD := ae_diff_fderiv_lift (trial_streamHyp (A.coeff k n))
  rw [dx]
  filter_upwards [ae_restrict_mem VK.isOpen_Ω.measurableSet, ae_restrict_of_ae hK,
    ae_restrict_of_ae hT, ae_restrict_of_ae hS, ae_restrict_of_ae hY, ae_restrict_of_ae hD]
    with x hx h1 h2 h3 h4 h5
  have hr : 1 < radius x := hx
  refine ⟨hx, h3, h4, ?_, h5⟩
  refine contDiffAt_baseStream l (fun q hq h1 h2 => (hKT q hq h1 h2).1) hr h4 ?_ ?_
  · intro hc
    exact h1 _ hc (Real.exp_log (lt_trans one_pos hr)).symm
  · intro hc
    exact h2 _ hc rfl

/-- **(P) a.e. on Ω, in the form of `ConvZeroData`.** -/
theorem convP_direct_ae (l : ℝ) (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6)
    (w : VK.TestSol κ₁) {b : Point → Idx → ℝ}
    (hb : ∀ y ∈ Ω ∩ baseOpen l, ∀ i, b y i = transportField l y i) :
    ∀ᵐ x ∂dx, flatPair (convP (fieldAt l) false 0 (trialLap A k n) (trialDx A k n)
        (trialDt A k n)) w.val x = (LC : ℂ) * ∑ j : Idx, conj (w.val x j) *
        ((∑ i : Idx, partialD i (fun y => (b y i : ℂ) * (trialSol A k n).val y j +
          (trialSol A k n).val y i * (b y j : ℂ)) x) -
        partialD j (fun y => ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x) := by
  filter_upwards [ae_goodPt l A k n] with x hg
  obtain ⟨e0, e1⟩ := direct_pt hb hg
  rw [flatPair, curlFn_convP_direct]
  simp only [Pi.zero_apply, mul_zero, zero_add, Fin.sum_univ_two] at e0 e1 ⊢
  linear_combination conj (w.val x 0) * e0 + conj (w.val x 1) * e1

/-- **(P†) a.e. on Ω, in the form of `ConvZeroData` (with `h = λ_c b·V`).** -/
theorem convP_adjoint_ae (l : ℝ) (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6)
    (w : VK.TestSol κ₁) {b : Point → Idx → ℝ}
    (hb : ∀ y ∈ Ω ∩ baseOpen l, ∀ i, b y i = transportField l y i) :
    ∀ᵐ x ∂dx, flatPair (convP (fieldAt l) true 0 (trialLap A k n) (trialDx A k n)
        (trialDt A k n)) w.val x =
      (conj (VK.curlAt w.val x) * convPhi b (trialSol A k n).val x -
        conj (w.val x 0) * partialD 1 (convPhi b (trialSol A k n).val) x +
        conj (w.val x 1) * partialD 0 (convPhi b (trialSol A k n).val) x +
        ∑ j : Idx, conj (w.val x j) *
          partialD j (fun y => (LC : ℂ) * ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x) +
      -((LC : ℂ) * ∑ i : Idx, ∑ j : Idx, conj (w.val x j) * ((b x i : ℂ) *
        (partialD i (trialSol A k n).val x j + partialD j (trialSol A k n).val x i))) := by
  filter_upwards [ae_goodPt l A k n] with x hg
  obtain ⟨hc, e0, e1⟩ := adjoint_pt hb hg
  rw [flatPair, hc]
  simp only [Fin.sum_univ_two] at e0 e1 ⊢
  linear_combination conj (w.val x 0) * e0 + conj (w.val x 1) * e1

/-! ## 8. The curl-slot representative is Lipschitz -/

theorem lip_phi {b : Point → Idx → ℝ} {Kb Bb : ℝ≥0}
    (hbL : ∀ i, LipschitzWith Kb (fun x => (b x i : ℂ))) (hbB : ∀ x i, ‖(b x i : ℂ)‖ ≤ Bb)
    (V : VK.TestSol κ₁) : ∃ K : ℝ≥0, LipschitzWith K (convPhi b V.val) := by
  obtain ⟨B, KV, hB, hL⟩ := testSol_bdd_lip V
  have m01 := lip_mul (hbL 0) (hL 1) (fun x => hbB x 0) (fun x => hB x 1)
  have m10 := lip_mul (hbL 1) (hL 0) (fun x => hbB x 1) (fun x => hB x 0)
  obtain ⟨Kp, hs⟩ : ∃ Kp : ℝ≥0, LipschitzWith Kp
      (fun x => (b x 0 : ℂ) * V.val x 1 - (b x 1 : ℂ) * V.val x 0) := ⟨_, m01.sub m10⟩
  refine ⟨‖(LC : ℂ)‖₊ * Kp, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have e : convPhi b V.val x - convPhi b V.val y = (LC : ℂ) *
      (((b x 0 : ℂ) * V.val x 1 - (b x 1 : ℂ) * V.val x 0) -
        ((b y 0 : ℂ) * V.val y 1 - (b y 1 : ℂ) * V.val y 0)) := by
    simp only [convPhi]; ring
  have h1 := hs.dist_le_mul x y
  rw [dist_eq_norm] at h1
  rw [dist_eq_norm, e, norm_mul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- The interface hypothesis on `b` implies the a.e. form used by `ConvZeroData`. -/
theorem ae_of_on {l : ℝ} {b : Point → Idx → ℝ}
    (hb : ∀ y ∈ Ω ∩ baseOpen l, ∀ i, b y i = transportField l y i) :
    ∀ᵐ x ∂dx, ∀ i, b x i = transportField l x i := by
  have hS : ∀ᵐ x ∂(volume : Measure Point), x ∈ baseOpen l := by
    rw [ae_iff]; exact volume_baseSeam l
  rw [dx]
  filter_upwards [ae_restrict_mem VK.isOpen_Ω.measurableSet, ae_restrict_of_ae hS] with x hx h1
  exact hb x ⟨hx, h1⟩

/-! ## 9. `ConvZeroData` from a bounded Lipschitz representative alone -/

lemma lip_LC_mul' {g : Point → ℂ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    LipschitzWith (‖(LC : ℂ)‖₊ * K) (fun y => (LC : ℂ) * g y) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := hg.dist_le_mul x y
  rw [dist_eq_norm] at h1
  rw [dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- **The order-0 data at `λ = l` from one bounded representative with Lipschitz components that equals
`transportField l` on Ω ∩ `baseOpen l`**: the pointwise identities are `convP_direct_ae`, `convP_adjoint_ae`
(with `φ = convPhi`, `h = λ_c b·V`); the Lipschitz clauses are `lip_products`, `lip_phi`. -/
theorem convZeroData_of_rep {A : TrialData.TrialArchive} {l : ℝ} {b : Point → Idx → ℝ} {Kb Bb : ℝ≥0}
    (hbL : ∀ i, LipschitzWith Kb (fun x => (b x i : ℂ))) (hbB : ∀ x i, ‖(b x i : ℂ)‖ ≤ Bb)
    (hb : ∀ y ∈ Ω ∩ baseOpen l, ∀ i, b y i = transportField l y i) : ConvZeroData A l := by
  intro k n w
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨⟨K, hG⟩, Kh, hh⟩ := lip_products hbL hbB (trialSol A k n)
    exact ⟨b, K, Kh, ae_of_on hb, hG, hh, convP_direct_ae l A k n w hb⟩
  · obtain ⟨-, Kh, hh⟩ := lip_products hbL hbB (trialSol A k n)
    obtain ⟨Kφ, hφ⟩ := lip_phi hbL hbB (trialSol A k n)
    exact ⟨b, convPhi b (trialSol A k n).val,
      fun y => (LC : ℂ) * ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i, Kφ, _,
      ae_of_on hb, hφ, lip_LC_mul' hh, convP_adjoint_ae l A k n w hb⟩

/-- **`ConvRep` with the fixed operators from a bounded Lipschitz representative near `λ_c` and
differentiation under the integral.** -/
theorem convRep_of_rep (A : TrialData.TrialArchive)
    (h : ∀ᶠ l in 𝓝 LC, ∃ (b : Point → Idx → ℝ) (Kb Bb : ℝ≥0),
      (∀ i, LipschitzWith Kb (fun x => (b x i : ℂ))) ∧ (∀ x i, ‖(b x i : ℂ)‖ ≤ Bb) ∧
      ∀ y ∈ Ω ∩ baseOpen l, ∀ i, b y i = transportField l y i)
    (hD : ConvDiffInt A) : ConvRep A (baseTransport LC) convT₁ :=
  convRep_of_data A (h.mono fun _ ⟨_, _, _, h1, h2, h3⟩ => convZeroData_of_rep h1 h2 h3) hD

end ConvPt
end Karman.Wake

#print axioms Karman.Wake.ConvPt.direct_pt
#print axioms Karman.Wake.ConvPt.adjoint_pt
#print axioms Karman.Wake.ConvPt.ae_goodPt
#print axioms Karman.Wake.ConvPt.convP_direct_ae
#print axioms Karman.Wake.ConvPt.convP_adjoint_ae
#print axioms Karman.Wake.ConvPt.lip_phi
#print axioms Karman.Wake.ConvPt.ae_of_on
#print axioms Karman.Wake.ConvPt.convZeroData_of_rep
#print axioms Karman.Wake.ConvPt.convRep_of_rep
