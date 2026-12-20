import Karman.CurlLift
import Karman.CurlIdentity

/-!
# The curl and the V_κ inner product of a trial field in log-polar variables

Part C of `notes/lean/trial-layer-spec.md`. For a `StreamHyp` stream `Ψ` (a function of the
log-polar variable `w = ξ + iθ = log z`), `ψ = liftStream Ψ c₀` is the planar stream and
`v = curlOf c ψ = c (∂₂ψ, −∂₁ψ)` the velocity. Write `Ψ_ξ = DΨ(w) 1`, `Ψ_θ = DΨ(w) i`
(`dξ`, `dθ`) and `ΔΨ = D²Ψ(w)(1,1) + D²Ψ(w)(i,i)` (`lapLP`, with `D²Ψ = fderiv (fderiv Ψ)`,
which exists a.e. by Rademacher since `DΨ` is Lipschitz; `0` where it does not exist).

C1 (pointwise). For `x` with `z = toC x ≠ 0` and any `w` with `exp w = z`:
* `v x = c (DΨ(w)(i z⁻¹), −DΨ(w)(z⁻¹))`, hence
  `Σ_k conj(v₁ x k) v₂ x k = |c|² |z|⁻² (conj Ψ₁_ξ Ψ₂_ξ + conj Ψ₁_θ Ψ₂_θ)(w)` (`vel_pair`);
* wherever `Dψ` is differentiable at `x` (almost every `x`, Rademacher on the plane),
  `curl v x = −c |z|⁻² ΔΨ(w)` (`curlAt_liftStream`, `ae_curlAt_liftStream`).
No null set is transported through `exp`: `DΨ(w') = Dψ(exp w') ∘ (exp w' ·)` holds for every
`w'`, so `DΨ` is differentiable at `w` whenever `Dψ` is differentiable at `exp w`, and the
second-derivative formula is the chain rule there.

C2 (the inner product). With `c = 2^{-1/2}` (`streamField`),
  `⟪v₁, v₂⟫_{V_κ} = ½ ∫_{0<ξ, −π<θ<π} (e^{−2ξ} conj(ΔΨ₁) ΔΨ₂ + κ conj(∇Ψ₁)·∇Ψ₂)`
(`inner_streamField_halfStrip`), from the curl identity (`VK.curl_identity`) and one change of
variables `x = e^{w}` for a general function (`integral_dx_eq_halfStrip`, Jacobian
`|e^w|² = e^{2ξ}`). For two streams with the same `ξL`, the strip is cut to `0 < ξ < ξL`
(`inner_streamField_rect`, a set integral over the rectangle in `ℝ × ℝ`) and written as the
iterated integral `∫_0^{ξL} ∫_{−π}^{π} … dθ dξ` (`inner_streamField_iter`). For streams with
`Ψ(conj w) = Ψ(w)` the half rectangle `0 < θ < π` gives the same value without the `½`
(`inner_streamField_even`).

Control: for the control stream of `CurlLift.lean`, the identity with the `½` dropped is false
(`ctrl_inner_ne_strip`).
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Set Filter Function
open scoped Topology NNReal ComplexConjugate Real

/-! ## Log-polar derivatives and the strip density -/

/-- `Ψ_ξ(w) = DΨ(w) 1`. -/
def dξ (Ψ : ℂ → ℂ) (w : ℂ) : ℂ := fderiv ℝ Ψ w 1

/-- `Ψ_θ(w) = DΨ(w) i`. -/
def dθ (Ψ : ℂ → ℂ) (w : ℂ) : ℂ := fderiv ℝ Ψ w Complex.I

/-- `Ψ_ξξ + Ψ_θθ` through the second derivative `fderiv (fderiv Ψ)` (zero where it does not
exist). -/
def lapLP (Ψ : ℂ → ℂ) (w : ℂ) : ℂ :=
  fderiv ℝ (fderiv ℝ Ψ) w 1 1 + fderiv ℝ (fderiv ℝ Ψ) w Complex.I Complex.I

/-- The integrand of the norm in log-polar variables:
`e^{−2ξ} conj(ΔΨ₁) ΔΨ₂ + κ (conj Ψ₁_ξ Ψ₂_ξ + conj Ψ₁_θ Ψ₂_θ)`. -/
def stripDensity (κ : ℝ) (Ψ₁ Ψ₂ : ℂ → ℂ) (w : ℂ) : ℂ :=
  (Real.exp (-2 * w.re) : ℂ) * (conj (lapLP Ψ₁ w) * lapLP Ψ₂ w) +
    (κ : ℂ) * (conj (dξ Ψ₁ w) * dξ Ψ₂ w + conj (dθ Ψ₁ w) * dθ Ψ₂ w)

/-- The open half strip `0 < ξ`, `−π < θ < π`. -/
def halfStrip : Set ℂ := Complex.re ⁻¹' Ioi 0 ∩ Complex.im ⁻¹' Ioo (-π) π

lemma measurableSet_halfStrip : MeasurableSet halfStrip :=
  (measurableSet_Ioi.preimage Complex.measurable_re).inter
    (measurableSet_Ioo.preimage Complex.measurable_im)

/-! ## Elementary identities -/

lemma toC_re (p : Point) : (toC p).re = p.1 := by
  show (Complex.equivRealProdCLM.symm p).re = p.1
  rw [Complex.equivRealProdCLM_symm_apply]
  simp

lemma toC_im (p : Point) : (toC p).im = p.2 := by
  show (Complex.equivRealProdCLM.symm p).im = p.2
  rw [Complex.equivRealProdCLM_symm_apply]
  simp

lemma toC_symm_eq (z : ℂ) : toC.symm z = z.re • axis 0 + z.im • axis 1 := by
  have h := toC.apply_symm_apply z
  ext
  · rw [← toC_re, h]
    simp [axis]
  · rw [← toC_im, h]
    simp [axis]

lemma toC_axis0 : toC (axis 0) = 1 := by
  apply Complex.ext <;> simp [toC_re, toC_im, axis]

lemma toC_axis1 : toC (axis 1) = Complex.I := by
  apply Complex.ext <;> simp [toC_re, toC_im, axis]

/-- An `ℝ`-linear map on `ℂ` is determined by its values at `1` and `i`. -/
lemma clm_apply_C (L : ℂ →L[ℝ] ℂ) (u : ℂ) : L u = u.re * L 1 + u.im * L Complex.I := by
  have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- A bilinear form on the plane on `a e₀ + b e₁`. -/
lemma bil_expand (B : Point →L[ℝ] Point →L[ℝ] ℂ) (a b : ℝ) :
    B (a • axis 0 + b • axis 1) (a • axis 0 + b • axis 1) =
      (a : ℂ) ^ 2 * B (axis 0) (axis 0) + (a : ℂ) * b * (B (axis 0) (axis 1) + B (axis 1) (axis 0)) +
        (b : ℂ) ^ 2 * B (axis 1) (axis 1) := by
  simp only [map_add, map_smul, add_apply, smul_apply,
    Complex.real_smul]
  ring

lemma hasFDerivAt_exp_real (w : ℂ) :
    HasFDerivAt Complex.exp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)) w := by
  have h : HasFDerivAt Complex.exp (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (Complex.exp w)).restrictScalars ℝ : ℂ →L[ℝ] ℂ)) w :=
    (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ
  convert h using 1
  refine ContinuousLinearMap.ext fun u => ?_
  simp [mul_comm]

/-- The real determinant of multiplication by `a` is `|a|²`. -/
lemma det_mul_real (a : ℂ) : (ContinuousLinearMap.mul ℝ ℂ a).det = Complex.normSq a := by
  have e : ((ContinuousLinearMap.mul ℝ ℂ a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      (LinearMap.mulLeft ℂ a).restrictScalars ℝ := by
    refine LinearMap.ext fun u => ?_
    simp
  rw [ContinuousLinearMap.det, e, LinearMap.det_restrictScalars, LinearMap.det_mulLeft,
    Algebra.norm_complex_apply]

/-! ## C1: the velocity and the curl at a point -/

/-- The curl of `c ∇^⊥ψ` at a point where `Dψ` is differentiable is `−c Δψ`. -/
lemma curlAt_curlOf (c : ℂ) {ψ : Point → ℂ} {x : Point}
    (hx : DifferentiableAt ℝ (fderiv ℝ ψ) x) :
    VK.curlAt (curlOf c ψ) x = -c * (fderiv ℝ (fderiv ℝ ψ) x (axis 0) (axis 0) +
      fderiv ℝ (fderiv ℝ ψ) x (axis 1) (axis 1)) := by
  have hD : fderiv ℝ (curlOf c ψ) x = (curlCLM c).comp (fderiv ℝ (fderiv ℝ ψ) x) := by
    rw [curlOf_eq]
    exact ((curlCLM c).hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  simp only [VK.curlAt, partialD, hD, ContinuousLinearMap.comp_apply, curlCLM_apply, ↓reduceIte,
    if_neg (show (1 : Idx) ≠ 0 by decide)]
  ring

namespace StreamHyp
variable {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ}

/-- `DΨ(w) u = Dψ(e^w)(e^w u)` for every `w` (`ψ = liftStream Ψ c₀`). -/
lemma fderiv_apply_eq (h : StreamHyp Ψ c₀ ξL) (w u : ℂ) :
    fderiv ℝ Ψ w u = fderiv ℝ (liftStream Ψ c₀) (toC.symm (Complex.exp w))
      (toC.symm (Complex.exp w * u)) := by
  have hz : toC (toC.symm (Complex.exp w)) ≠ 0 := by
    rw [toC.apply_symm_apply]
    exact Complex.exp_ne_zero w
  rw [h.fderiv_liftStream_eq hz (by rw [toC.apply_symm_apply])]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.mul_apply', toC.apply_symm_apply]
  rw [inv_mul_cancel_left₀ (Complex.exp_ne_zero w)]

/-- `DΨ` as a function of `w`, through the planar `Dψ`. -/
lemma fderiv_eq_fun (h : StreamHyp Ψ c₀ ξL) :
    fderiv ℝ Ψ = fun w => (fderiv ℝ (liftStream Ψ c₀) (toC.symm (Complex.exp w))).comp
      (ContinuousLinearMap.compL ℝ ℂ ℂ Point (toC.symm : ℂ →L[ℝ] Point)
        (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w))) := by
  funext w
  refine ContinuousLinearMap.ext fun u => ?_
  rw [h.fderiv_apply_eq w u]
  simp

/-- The second derivative of `Ψ` at `w`, where `Dψ` is differentiable at `e^w`. -/
lemma fderiv2_apply (h : StreamHyp Ψ c₀ ξL) (w a u : ℂ)
    (hd : DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) (toC.symm (Complex.exp w))) :
    fderiv ℝ (fderiv ℝ Ψ) w a u =
      fderiv ℝ (liftStream Ψ c₀) (toC.symm (Complex.exp w)) (toC.symm (Complex.exp w * a * u)) +
        fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) (toC.symm (Complex.exp w))
          (toC.symm (Complex.exp w * a)) (toC.symm (Complex.exp w * u)) := by
  have hE := hasFDerivAt_exp_real w
  have hc : HasFDerivAt (fun w' => fderiv ℝ (liftStream Ψ c₀) (toC.symm (Complex.exp w')))
      ((fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) (toC.symm (Complex.exp w))).comp
        ((toC.symm : ℂ →L[ℝ] Point).comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)))) w :=
    hd.hasFDerivAt.comp w ((toC.symm : ℂ →L[ℝ] Point).hasFDerivAt.comp w hE)
  have hd' : HasFDerivAt (fun w' => ContinuousLinearMap.compL ℝ ℂ ℂ Point
      (toC.symm : ℂ →L[ℝ] Point) (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w')))
      ((ContinuousLinearMap.compL ℝ ℂ ℂ Point (toC.symm : ℂ →L[ℝ] Point)).comp
        ((ContinuousLinearMap.mul ℝ ℂ).comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)))) w :=
    (ContinuousLinearMap.compL ℝ ℂ ℂ Point (toC.symm : ℂ →L[ℝ] Point)).hasFDerivAt.comp w
      ((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp w hE)
  rw [h.fderiv_eq_fun, (hc.clm_comp hd').fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe]

/-- `ΔΨ(w) = |z|² Δψ(x)` for `e^w = z = toC x`, where `Dψ` is differentiable at `x`. -/
lemma lapLP_eq (h : StreamHyp Ψ c₀ ξL) {x : Point} {w : ℂ} (hw : Complex.exp w = toC x)
    (hd : DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) x) :
    lapLP Ψ w = (Complex.normSq (toC x) : ℂ) *
      (fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) x (axis 0) (axis 0) +
        fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) x (axis 1) (axis 1)) := by
  have hx : toC.symm (Complex.exp w) = x := by rw [hw, toC.symm_apply_apply]
  subst hx
  rw [lapLP, h.fderiv2_apply w 1 1 hd, h.fderiv2_apply w Complex.I Complex.I hd,
    toC.apply_symm_apply]
  have hI : Complex.exp w * Complex.I * Complex.I = -Complex.exp w := by
    rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
  rw [hI, mul_one, mul_one, map_neg, map_neg, toC_symm_eq (Complex.exp w),
    toC_symm_eq (Complex.exp w * Complex.I), bil_expand, bil_expand]
  simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.normSq_apply]
  push_cast
  ring

/-- **C1, curl.** Where `Dψ` is differentiable at `x` and `e^w = toC x`:
`curl v(x) = −c |z|⁻² ΔΨ(w)`. -/
theorem curlAt_liftStream (h : StreamHyp Ψ c₀ ξL) (c : ℂ) {x : Point} {w : ℂ}
    (hw : Complex.exp w = toC x) (hd : DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) x) :
    VK.curlAt (curlOf c (liftStream Ψ c₀)) x =
      -c * ((Complex.normSq (toC x) : ℂ)⁻¹ * lapLP Ψ w) := by
  have hn : (Complex.normSq (toC x) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ← hw]
    exact (Complex.normSq_pos.2 (Complex.exp_ne_zero w)).ne'
  rw [curlAt_curlOf c hd, h.lapLP_eq hw hd, ← mul_assoc _ (Complex.normSq (toC x) : ℂ),
    inv_mul_cancel₀ hn, one_mul]

/-- Rademacher: `Dψ` is differentiable almost everywhere. -/
lemma ae_differentiableAt (h : StreamHyp Ψ c₀ ξL) :
    ∀ᵐ x ∂(volume : Measure Point), DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) x := by
  obtain ⟨K, hK⟩ := h.lipschitz_fderiv_liftStream
  exact hK.ae_differentiableAt

lemma toC_ne_zero_of_mem {x : Point} (hx : x ∈ Ω) : toC x ≠ 0 := by
  intro h0
  have h1 := norm_toC x
  rw [h0, norm_zero] at h1
  have h2 : 1 < radius x := hx
  linarith

/-- **C1, curl, a.e. on Ω**, at the principal logarithm. -/
theorem ae_curlAt_liftStream (h : StreamHyp Ψ c₀ ξL) (c : ℂ) :
    ∀ᵐ x ∂dx, VK.curlAt (curlOf c (liftStream Ψ c₀)) x =
      -c * ((Complex.normSq (toC x) : ℂ)⁻¹ * lapLP Ψ (Complex.log (toC x))) := by
  filter_upwards [ae_restrict_mem VK.isOpen_Ω.measurableSet, ae_restrict_of_ae h.ae_differentiableAt]
    with x hx hd
  exact h.curlAt_liftStream c (Complex.exp_log (toC_ne_zero_of_mem hx)) hd

/-- **C1, velocity.** For `e^w = z = toC x ≠ 0`: `v x = c (DΨ(w)(i z⁻¹), −DΨ(w)(z⁻¹))`, in
components through `Ψ_ξ`, `Ψ_θ`. -/
theorem curlOf_liftStream_apply (h : StreamHyp Ψ c₀ ξL) (c : ℂ) {x : Point} {w : ℂ}
    (hz : toC x ≠ 0) (hw : Complex.exp w = toC x) :
    curlOf c (liftStream Ψ c₀) x 0 =
        c * (-((toC x)⁻¹.im : ℂ) * dξ Ψ w + ((toC x)⁻¹.re : ℂ) * dθ Ψ w) ∧
      curlOf c (liftStream Ψ c₀) x 1 =
        -c * (((toC x)⁻¹.re : ℂ) * dξ Ψ w + ((toC x)⁻¹.im : ℂ) * dθ Ψ w) := by
  have e := h.fderiv_liftStream_eq hz hw
  constructor
  · simp only [curlOf, ↓reduceIte, e, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.mul_apply', toC_axis1]
    rw [clm_apply_C (fderiv ℝ Ψ w), Complex.mul_I_re, Complex.mul_I_im]
    simp only [dξ, dθ]
    push_cast
    ring
  · simp only [curlOf, if_neg (show (1 : Idx) ≠ 0 by decide), e, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.mul_apply', toC_axis0, mul_one]
    rw [clm_apply_C (fderiv ℝ Ψ w)]
    simp only [dξ, dθ]
    ring

end StreamHyp

/-- **C1, velocity pairing.** `Σ_k conj(v₁ x k) v₂ x k = |c|² |z|⁻² (conj Ψ₁_ξ Ψ₂_ξ + conj Ψ₁_θ Ψ₂_θ)(w)`
for `e^w = z = toC x ≠ 0`. -/
theorem vel_pair {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξ₁ ξ₂ : ℝ} (h₁ : StreamHyp Ψ₁ c₁ ξ₁)
    (h₂ : StreamHyp Ψ₂ c₂ ξ₂) (c : ℂ) {x : Point} {w : ℂ} (hz : toC x ≠ 0)
    (hw : Complex.exp w = toC x) :
    ∑ k : Idx, conj (curlOf c (liftStream Ψ₁ c₁) x k) * curlOf c (liftStream Ψ₂ c₂) x k =
      conj c * c * ((Complex.normSq (toC x) : ℂ)⁻¹ *
        (conj (dξ Ψ₁ w) * dξ Ψ₂ w + conj (dθ Ψ₁ w) * dθ Ψ₂ w)) := by
  obtain ⟨a0, a1⟩ := h₁.curlOf_liftStream_apply c hz hw
  obtain ⟨b0, b1⟩ := h₂.curlOf_liftStream_apply c hz hw
  have hn : ((Complex.normSq (toC x))⁻¹ : ℝ) =
      (toC x)⁻¹.re * (toC x)⁻¹.re + (toC x)⁻¹.im * (toC x)⁻¹.im := by
    rw [← Complex.normSq_inv, Complex.normSq_apply]
  rw [Fin.sum_univ_two, a0, a1, b0, b1, ← Complex.ofReal_inv, hn]
  simp only [map_mul, map_add, map_neg, Complex.conj_ofReal]
  push_cast
  ring

/-- The pointwise integrand of the curl form, at a point where both `Dψᵢ` are differentiable. -/
theorem pair_formula {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξ₁ ξ₂ : ℝ} (h₁ : StreamHyp Ψ₁ c₁ ξ₁)
    (h₂ : StreamHyp Ψ₂ c₂ ξ₂) (c : ℂ) (κ : ℝ) {x : Point} {w : ℂ} (hz : toC x ≠ 0)
    (hw : Complex.exp w = toC x)
    (hd₁ : DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ₁ c₁)) x)
    (hd₂ : DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ₂ c₂)) x) :
    conj (VK.curlAt (curlOf c (liftStream Ψ₁ c₁)) x) * VK.curlAt (curlOf c (liftStream Ψ₂ c₂)) x +
        (κ : ℂ) * ∑ k : Idx, conj (curlOf c (liftStream Ψ₁ c₁) x k) * curlOf c (liftStream Ψ₂ c₂) x k =
      conj c * c * ((Complex.normSq (toC x) : ℂ)⁻¹ * stripDensity κ Ψ₁ Ψ₂ w) := by
  have he : Real.exp (-2 * w.re) = (Complex.normSq (toC x))⁻¹ := by
    rw [← hw, Complex.normSq_eq_norm_sq, Complex.norm_exp, pow_two, ← Real.exp_add, ← Real.exp_neg]
    ring_nf
  rw [h₁.curlAt_liftStream c hw hd₁, h₂.curlAt_liftStream c hw hd₂, vel_pair h₁ h₂ c hz hw,
    stripDensity, he]
  simp only [map_mul, map_neg, map_inv₀, Complex.conj_ofReal]
  push_cast
  ring

/-- The pointwise identity almost everywhere on Ω, at the principal logarithm. -/
theorem ae_pair {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξ₁ ξ₂ : ℝ} (h₁ : StreamHyp Ψ₁ c₁ ξ₁)
    (h₂ : StreamHyp Ψ₂ c₂ ξ₂) (c : ℂ) (κ : ℝ) :
    ∀ᵐ x ∂dx, conj (VK.curlAt (curlOf c (liftStream Ψ₁ c₁)) x) *
        VK.curlAt (curlOf c (liftStream Ψ₂ c₂)) x +
        (κ : ℂ) * ∑ k : Idx, conj (curlOf c (liftStream Ψ₁ c₁) x k) * curlOf c (liftStream Ψ₂ c₂) x k =
      conj c * c * ((Complex.normSq (toC x) : ℂ)⁻¹ *
        stripDensity κ Ψ₁ Ψ₂ (Complex.log (toC x))) := by
  filter_upwards [ae_restrict_mem VK.isOpen_Ω.measurableSet,
    ae_restrict_of_ae h₁.ae_differentiableAt, ae_restrict_of_ae h₂.ae_differentiableAt]
    with x hx hd₁ hd₂
  have hz := StreamHyp.toC_ne_zero_of_mem hx
  exact pair_formula h₁ h₂ c κ hz (Complex.exp_log hz) hd₁ hd₂

/-! ## The curl form of the inner product -/

/-- `⟪u, v⟫ = ∫_Ω conj(curl u) curl v + κ ∫_Ω conj(u)·v` for trial fields (curl identity). -/
theorem form_eq_curl (κ : ℝ) {u v : Field ℂ} (hu : VK.LipSol u) (hv : VK.LipSol v) :
    VK.form κ u v = ∫ x, (conj (VK.curlAt u x) * VK.curlAt v x +
      (κ : ℂ) * ∑ k : Idx, conj (u x k) * v x k) ∂dx := by
  have I := fun i j k l => VK.integrable_prod_partialD hv hu i j k l
  have hG : Integrable (fun x => ∑ i : Idx, ∑ k : Idx,
      conj (partialD i u x k) * partialD i v x k) dx :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => I i i k k).restrict
  have hC : Integrable (fun x => conj (VK.curlAt u x) * VK.curlAt v x) dx := by
    have := ((I 0 0 1 1).sub (I 0 1 1 0)).sub ((I 1 0 0 1).sub (I 1 1 0 0))
    refine this.restrict.congr (ae_of_all _ fun x => ?_)
    simp only [VK.curlAt, map_sub, Pi.sub_apply]
    ring
  have hZ : Integrable (fun x => (κ : ℂ) * ∑ k : Idx, conj (u x k) * v x k) dx := by
    obtain ⟨D, hD⟩ := hu.bound
    exact ((integrable_finsetSum _ fun k _ => (hv.integrable_comp k).bdd_mul
      ((Complex.continuous_conj.comp ((continuous_apply k).comp hu.continuous)).aestronglyMeasurable)
      (ae_of_all _ fun x => by simpa using hD k x)).const_mul (κ : ℂ)).restrict
  unfold VK.form VK.jet
  rw [integral_add hG hZ, integral_add hC hZ, VK.curl_identity hv hu]

/-! ## C2: the change of variables `x = e^w` -/

lemma exp_image_halfStrip :
    Complex.exp '' halfStrip = {z : ℂ | 1 < ‖z‖} ∩ Complex.slitPlane := by
  ext z
  constructor
  · rintro ⟨w, ⟨hre, him⟩, rfl⟩
    simp only [mem_preimage, mem_Ioi, mem_Ioo] at hre him
    refine ⟨?_, ?_⟩
    · show 1 < ‖Complex.exp w‖
      rw [Complex.norm_exp]
      exact Real.one_lt_exp_iff.2 hre
    · rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, Complex.exp_ne_zero w⟩
      rw [← Complex.log_im, Complex.log_exp him.1 him.2.le]
      exact him.2.ne
  · rintro ⟨h1, h2⟩
    have h1' : 1 < ‖z‖ := h1
    have hz : z ≠ 0 := Complex.slitPlane_ne_zero h2
    refine ⟨Complex.log z, ⟨?_, ?_⟩, Complex.exp_log hz⟩
    · show 0 < (Complex.log z).re
      rw [Complex.log_re]
      exact Real.log_pos h1'
    · show (Complex.log z).im ∈ Ioo (-π) π
      rw [Complex.log_im]
      exact ⟨Complex.neg_pi_lt_arg z,
        lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.1 h2).1⟩

lemma injOn_exp_halfStrip : InjOn Complex.exp halfStrip := by
  intro w₁ h₁ w₂ h₂ he
  have := congrArg Complex.log he
  rwa [Complex.log_exp h₁.2.1 h₁.2.2.le, Complex.log_exp h₂.2.1 h₂.2.2.le] at this

/-- **Change of variables.** For any `F : Point → ℂ`,
`∫_Ω F = ∫_{halfStrip} |e^w|² F(e^w)`. -/
theorem integral_dx_eq_halfStrip (F : Point → ℂ) :
    ∫ x, F x ∂dx = ∫ w in halfStrip,
      (Complex.normSq (Complex.exp w)) • F (toC.symm (Complex.exp w)) := by
  have he : ∀ p : Point, Complex.measurableEquivRealProd.symm p = toC p := fun p => by
    apply Complex.ext <;> simp [toC_re, toC_im, Complex.measurableEquivRealProd_symm_apply]
  have hset : Complex.measurableEquivRealProd.symm ⁻¹' ({z : ℂ | 1 < ‖z‖} ∩ Complex.slitPlane) =
      Ω ∩ polarCoord.source := by
    ext p
    simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, he, norm_toC, Complex.mem_slitPlane_iff,
      polarCoord_source, mem_union, toC_re, toC_im]
    rfl
  have hΩ : (Ω : Set Point) =ᵐ[volume]
      Complex.measurableEquivRealProd.symm ⁻¹' ({z : ℂ | 1 < ‖z‖} ∩ Complex.slitPlane) := by
    rw [hset]
    have := (EventuallyEq.refl (ae volume) (Ω : Set Point)).inter polarCoord_source_ae_eq_univ
    rw [inter_univ] at this
    exact this.symm
  calc ∫ x, F x ∂dx = ∫ x in Ω, F x := rfl
    _ = ∫ x in Complex.measurableEquivRealProd.symm ⁻¹' ({z : ℂ | 1 < ‖z‖} ∩ Complex.slitPlane),
          F (toC.symm (Complex.measurableEquivRealProd.symm x)) := by
        rw [setIntegral_congr_set hΩ]
        simp only [he, ContinuousLinearEquiv.symm_apply_apply]
    _ = ∫ z in {z : ℂ | 1 < ‖z‖} ∩ Complex.slitPlane, F (toC.symm z) :=
        (Complex.volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
          (MeasurableEquiv.measurableEmbedding _) (fun z => F (toC.symm z)) _
    _ = ∫ z in Complex.exp '' halfStrip, F (toC.symm z) := by rw [exp_image_halfStrip]
    _ = ∫ w in halfStrip, |(ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)).det| •
          F (toC.symm (Complex.exp w)) :=
        integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_halfStrip
          (fun w _ => (hasFDerivAt_exp_real w).hasFDerivWithinAt) injOn_exp_halfStrip _
    _ = _ := by simp_rw [det_mul_real, abs_of_nonneg (Complex.normSq_nonneg _)]

lemma conj_inv_sqrt_two_mul : conj ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **C2.** The `V_κ` inner product of two trial fields of log-polar streams, as an integral over
the half strip `0 < ξ`, `−π < θ < π`. -/
theorem inner_streamField_halfStrip {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξ₁ ξ₂ : ℝ}
    (h₁ : StreamHyp Ψ₁ c₁ ξ₁) (h₂ : StreamHyp Ψ₂ c₂ ξ₂) (κ : ℝ) [Fact (0 < κ)] :
    inner ℂ (VK.toVκ κ (streamField Ψ₁ c₁ ξ₁ h₁ κ)) (VK.toVκ κ (streamField Ψ₂ c₂ ξ₂ h₂ κ)) =
      (1 / 2 : ℂ) * ∫ w in halfStrip, stripDensity κ Ψ₁ Ψ₂ w := by
  rw [VK.inner_toVκ, streamField_val, streamField_val,
    form_eq_curl κ (h₁.curlOf_liftStream_lipSol _) (h₂.curlOf_liftStream_lipSol _),
    integral_congr_ae (ae_pair h₁ h₂ _ κ), integral_dx_eq_halfStrip, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_halfStrip fun w hw => ?_
  have hn : (Complex.normSq (Complex.exp w) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Complex.normSq_pos.2 (Complex.exp_ne_zero w)).ne'
  simp only [toC.apply_symm_apply, Complex.log_exp hw.2.1 hw.2.2.le, Complex.real_smul,
    conj_inv_sqrt_two_mul]
  field_simp

/-! ## The cut at `ξL`, the rectangle and the iterated integral -/

namespace StreamHyp
variable {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ}

/-- `D²Ψ = 0` on the closed half-plane `Re w ≥ ξL`. -/
lemma fderiv2_far (h : StreamHyp Ψ c₀ ξL) {w : ℂ} (hw : ξL ≤ w.re) :
    fderiv ℝ (fderiv ℝ Ψ) w = 0 := by
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ Ψ) w
  · have hint : (interior {v : ℂ | ξL ≤ v.re}).Nonempty := by
      refine ⟨((ξL + 1 : ℝ) : ℂ), mem_interior_iff_mem_nhds.2 ?_⟩
      have ho : IsOpen {v : ℂ | ξL < v.re} := isOpen_lt continuous_const Complex.continuous_re
      have hm : ((ξL + 1 : ℝ) : ℂ) ∈ {v : ℂ | ξL < v.re} := by
        show ξL < ((ξL + 1 : ℝ) : ℂ).re
        rw [Complex.ofReal_re]
        linarith
      filter_upwards [ho.mem_nhds hm] with v hv
      exact le_of_lt hv
    have hU : UniqueDiffWithinAt ℝ {v : ℂ | ξL ≤ v.re} w :=
      uniqueDiffWithinAt_convex (convex_halfSpace_re_ge ξL) hint (subset_closure hw)
    have h0 : HasFDerivWithinAt (fderiv ℝ Ψ) (0 : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)) {v : ℂ | ξL ≤ v.re} w :=
      (hasFDerivWithinAt_const (0 : ℂ →L[ℝ] ℂ) w _).congr (fun v hv => h.fderiv_far hv)
        (h.fderiv_far hw)
    exact hU.eq hd.hasFDerivAt.hasFDerivWithinAt h0
  · exact fderiv_zero_of_not_differentiableAt hd

lemma norm_lapLP_le (h : StreamHyp Ψ c₀ ξL) : ∃ C, ∀ w, ‖lapLP Ψ w‖ ≤ C := by
  obtain ⟨K, hK⟩ := h.lip
  refine ⟨2 * K, fun w => ?_⟩
  have hB : ‖fderiv ℝ (fderiv ℝ Ψ) w‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hK
  have h1 : ∀ u : ℂ, ‖u‖ = 1 → ‖fderiv ℝ (fderiv ℝ Ψ) w u u‖ ≤ K := fun u hu => by
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ Ψ) w‖ * ‖u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ K := by rw [hu, mul_one, mul_one]; exact hB
  calc ‖lapLP Ψ w‖ ≤ _ := norm_add_le _ _
    _ ≤ K + K := add_le_add (h1 1 (by simp)) (h1 Complex.I (by simp))
    _ = 2 * K := by ring

end StreamHyp

lemma stripDensity_far {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξL : ℝ} (h₁ : StreamHyp Ψ₁ c₁ ξL)
    (h₂ : StreamHyp Ψ₂ c₂ ξL) (κ : ℝ) {w : ℂ} (hw : ξL ≤ w.re) : stripDensity κ Ψ₁ Ψ₂ w = 0 := by
  simp [stripDensity, lapLP, dξ, dθ, h₁.fderiv2_far hw, h₂.fderiv2_far hw, h₁.fderiv_far hw,
    h₂.fderiv_far hw]

lemma measurable_lapLP (Ψ : ℂ → ℂ) : Measurable (lapLP Ψ) := by
  have h : ∀ u : ℂ, Measurable fun w => fderiv ℝ (fderiv ℝ Ψ) w u u := fun u =>
    ((ContinuousLinearMap.apply ℝ ℂ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) u).continuous).measurable.comp
      (measurable_fderiv ℝ (fderiv ℝ Ψ))
  exact (h 1).add (h Complex.I)

lemma measurable_stripDensity (κ : ℝ) (Ψ₁ Ψ₂ : ℂ → ℂ) : Measurable (stripDensity κ Ψ₁ Ψ₂) := by
  have hξ : ∀ Ψ : ℂ → ℂ, Measurable (dξ Ψ) := fun Ψ => measurable_fderiv_apply_const ℝ Ψ 1
  have hθ : ∀ Ψ : ℂ → ℂ, Measurable (dθ Ψ) := fun Ψ =>
    measurable_fderiv_apply_const ℝ Ψ Complex.I
  have hc : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
  have he : Measurable fun w : ℂ => ((Real.exp (-2 * w.re) : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re))).measurable
  exact (he.mul ((hc.comp (measurable_lapLP Ψ₁)).mul (measurable_lapLP Ψ₂))).add
    (measurable_const.mul (((hc.comp (hξ Ψ₁)).mul (hξ Ψ₂)).add ((hc.comp (hθ Ψ₁)).mul (hθ Ψ₂))))

lemma norm_conj_mul_le {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖conj a * b‖ ≤ A * B := by
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

/-- The strip density is bounded on `Re w ≥ 0`. -/
lemma stripDensity_bound {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξ₁ ξ₂ : ℝ} (h₁ : StreamHyp Ψ₁ c₁ ξ₁)
    (h₂ : StreamHyp Ψ₂ c₂ ξ₂) (κ : ℝ) :
    ∃ C, ∀ w : ℂ, 0 ≤ w.re → ‖stripDensity κ Ψ₁ Ψ₂ w‖ ≤ C := by
  obtain ⟨L₁, hL₁⟩ := h₁.norm_lapLP_le
  obtain ⟨L₂, hL₂⟩ := h₂.norm_lapLP_le
  obtain ⟨M₁, hM₁⟩ := h₁.bound
  obtain ⟨M₂, hM₂⟩ := h₂.bound
  have hd : ∀ {Ψ : ℂ → ℂ} {M : ℝ}, (∀ w, ‖fderiv ℝ Ψ w‖ ≤ M) → ∀ u w : ℂ, ‖u‖ = 1 →
      ‖fderiv ℝ Ψ w u‖ ≤ M := fun hM u w hu =>
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [hu, mul_one]; exact hM w)
  refine ⟨1 * (L₁ * L₂) + |κ| * (M₁ * M₂ + M₁ * M₂), fun w hw => ?_⟩
  have he : ‖((Real.exp (-2 * w.re) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  unfold stripDensity
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul he (norm_conj_mul_le (hL₁ w) (hL₂ w)) (norm_nonneg _) zero_le_one
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (norm_conj_mul_le (hd hM₁ 1 w (by simp)) (hd hM₂ 1 w (by simp)))
      (norm_conj_mul_le (hd hM₁ Complex.I w (by simp)) (hd hM₂ Complex.I w (by simp)))))
      (abs_nonneg κ)

lemma measurable_rectMap : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I :=
  ((Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable

/-- The strip density is integrable on the rectangle `(0, ξL) × (−π, π)`. -/
lemma integrableOn_rect {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξ₁ ξ₂ : ℝ} (h₁ : StreamHyp Ψ₁ c₁ ξ₁)
    (h₂ : StreamHyp Ψ₂ c₂ ξ₂) (κ a : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => stripDensity κ Ψ₁ Ψ₂ (p.1 + p.2 * Complex.I))
      (Ioo 0 a ×ˢ Ioo (-π) π) := by
  obtain ⟨C, hC⟩ := stripDensity_bound h₁ h₂ κ
  have hfin : (volume : Measure (ℝ × ℝ)) (Ioo 0 a ×ˢ Ioo (-π) π) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hfin
    ((measurable_stripDensity κ Ψ₁ Ψ₂).comp measurable_rectMap).aestronglyMeasurable C ?_
  refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2
    (Eventually.of_forall fun p hp => hC _ ?_)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, add_zero, sub_self]
  exact hp.1.1.le

/-- **C2, cut at `ξL`.** For two streams with the same `ξL`, the inner product is the integral
over the rectangle `0 < ξ < ξL`, `−π < θ < π` of `ℝ × ℝ`. -/
theorem inner_streamField_rect {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξL : ℝ}
    (h₁ : StreamHyp Ψ₁ c₁ ξL) (h₂ : StreamHyp Ψ₂ c₂ ξL) (κ : ℝ) [Fact (0 < κ)] :
    inner ℂ (VK.toVκ κ (streamField Ψ₁ c₁ ξL h₁ κ)) (VK.toVκ κ (streamField Ψ₂ c₂ ξL h₂ κ)) =
      (1 / 2 : ℂ) * ∫ p in Ioo 0 ξL ×ˢ Ioo (-π) π,
        stripDensity κ Ψ₁ Ψ₂ (p.1 + p.2 * Complex.I) := by
  rw [inner_streamField_halfStrip h₁ h₂ κ]
  congr 1
  set S' : Set ℂ := Complex.re ⁻¹' Ioo 0 ξL ∩ Complex.im ⁻¹' Ioo (-π) π
  have hsub : S' ⊆ halfStrip := fun w hw => ⟨hw.1.1, hw.2⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_halfStrip hsub
    (fun w hw => stripDensity_far h₁ h₂ κ (not_lt.1 fun hlt => hw.2 ⟨⟨hw.1.1, hlt⟩, hw.1.2⟩))]
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (stripDensity κ Ψ₁ Ψ₂) S']
  have hmap : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + p.2 * Complex.I :=
    fun p => by apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' S' = Ioo 0 ξL ×ˢ Ioo (-π) π := by
    ext p
    simp [S', Complex.measurableEquivRealProd_symm_apply]
  simp only [hpre, hmap]

/-- **C2, iterated.** `⟪v₁, v₂⟫ = ½ ∫_0^{ξL} ∫_{−π}^{π} stripDensity dθ dξ` (open intervals). -/
theorem inner_streamField_iter {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξL : ℝ}
    (h₁ : StreamHyp Ψ₁ c₁ ξL) (h₂ : StreamHyp Ψ₂ c₂ ξL) (κ : ℝ) [Fact (0 < κ)] :
    inner ℂ (VK.toVκ κ (streamField Ψ₁ c₁ ξL h₁ κ)) (VK.toVκ κ (streamField Ψ₂ c₂ ξL h₂ κ)) =
      (1 / 2 : ℂ) * ∫ ξ in Ioo 0 ξL, ∫ θ in Ioo (-π) π,
        stripDensity κ Ψ₁ Ψ₂ (ξ + θ * Complex.I) := by
  rw [inner_streamField_rect h₁ h₂ κ]
  have hint := integrableOn_rect h₁ h₂ κ ξL
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]

/-! ## Streams even under `w ↦ conj w` -/

section Even
variable {Ψ : ℂ → ℂ}

lemma fderiv_conj_eq (hΨ : ∀ w, Ψ (conj w) = Ψ w) (w : ℂ) :
    fderiv ℝ Ψ w = (fderiv ℝ Ψ (conj w)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  have e : Ψ = Ψ ∘ Complex.conjCLE := funext fun v => by simp [hΨ]
  conv_lhs => rw [e]
  rw [Complex.conjCLE.comp_right_fderiv, Complex.conjCLE_apply]

lemma fderiv2_conj (hΨ : ∀ w, Ψ (conj w) = Ψ w) (w a u : ℂ) :
    fderiv ℝ (fderiv ℝ Ψ) w a u = fderiv ℝ (fderiv ℝ Ψ) (conj w) (conj a) (conj u) := by
  let Φ : (ℂ →L[ℝ] ℂ) ≃L[ℝ] (ℂ →L[ℝ] ℂ) :=
    ContinuousLinearEquiv.arrowCongr Complex.conjCLE.symm (ContinuousLinearEquiv.refl ℝ ℂ)
  have hΦ : ∀ L : ℂ →L[ℝ] ℂ, Φ L = L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := fun L =>
    ContinuousLinearMap.ext fun v => by simp [Φ]
  have e : fderiv ℝ Ψ = Φ ∘ (fderiv ℝ Ψ ∘ Complex.conjCLE) := funext fun v => by
    simp only [Function.comp_apply, hΦ, Complex.conjCLE_apply]
    exact fderiv_conj_eq hΨ v
  rw [show fderiv ℝ (fderiv ℝ Ψ) w = fderiv ℝ (Φ ∘ (fderiv ℝ Ψ ∘ Complex.conjCLE)) w from
    congrArg (fun f => fderiv ℝ f w) e, Φ.comp_fderiv, Complex.conjCLE.comp_right_fderiv]
  simp [hΦ]

lemma lapLP_conj (hΨ : ∀ w, Ψ (conj w) = Ψ w) (w : ℂ) : lapLP Ψ (conj w) = lapLP Ψ w := by
  simp only [lapLP]
  rw [fderiv2_conj hΨ w 1 1, fderiv2_conj hΨ w Complex.I Complex.I]
  simp

lemma dξ_conj (hΨ : ∀ w, Ψ (conj w) = Ψ w) (w : ℂ) : dξ Ψ (conj w) = dξ Ψ w := by
  simp only [dξ]
  rw [fderiv_conj_eq hΨ w]
  simp

lemma dθ_conj (hΨ : ∀ w, Ψ (conj w) = Ψ w) (w : ℂ) : dθ Ψ (conj w) = -dθ Ψ w := by
  simp only [dθ]
  rw [fderiv_conj_eq hΨ w]
  simp

end Even

lemma stripDensity_conj {Ψ₁ Ψ₂ : ℂ → ℂ} (he₁ : ∀ w, Ψ₁ (conj w) = Ψ₁ w)
    (he₂ : ∀ w, Ψ₂ (conj w) = Ψ₂ w) (κ : ℝ) (w : ℂ) :
    stripDensity κ Ψ₁ Ψ₂ (conj w) = stripDensity κ Ψ₁ Ψ₂ w := by
  simp only [stripDensity, lapLP_conj he₁, lapLP_conj he₂, dξ_conj he₁, dξ_conj he₂,
    dθ_conj he₁, dθ_conj he₂, Complex.conj_re, map_neg]
  ring

/-- For an even function on `(−π, π)`, the integral is twice the integral over `(0, π)`. -/
lemma integral_Ioo_even {g : ℝ → ℂ} (hg : ∀ θ, g (-θ) = g θ)
    (hi : IntegrableOn g (Ioc (-π) π)) :
    ∫ θ in Ioo (-π) π, g θ = 2 * ∫ θ in Ioo 0 π, g θ := by
  have hπ := Real.pi_pos
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hπ.le]
  have h1 : IntervalIntegrable g volume (-π) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      (hi.mono_set (Ioc_subset_Ioc le_rfl hπ.le))
  have h2 : IntervalIntegrable g volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le).2
      (hi.mono_set (Ioc_subset_Ioc (by linarith) le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h3 : ∫ θ in (-π)..0, g θ = ∫ θ in (0 : ℝ)..π, g θ := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) g
    simp only [hg, neg_zero] at this
    exact this.symm
  rw [h3]
  ring

/-- **C2, streams even under `w ↦ conj w`.** The half rectangle `0 < θ < π`, without the `½`. -/
theorem inner_streamField_even {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξL : ℝ}
    (h₁ : StreamHyp Ψ₁ c₁ ξL) (h₂ : StreamHyp Ψ₂ c₂ ξL)
    (he₁ : ∀ w, Ψ₁ (conj w) = Ψ₁ w) (he₂ : ∀ w, Ψ₂ (conj w) = Ψ₂ w) (κ : ℝ) [Fact (0 < κ)] :
    inner ℂ (VK.toVκ κ (streamField Ψ₁ c₁ ξL h₁ κ)) (VK.toVκ κ (streamField Ψ₂ c₂ ξL h₂ κ)) =
      ∫ ξ in Ioo 0 ξL, ∫ θ in Ioo 0 π, stripDensity κ Ψ₁ Ψ₂ (ξ + θ * Complex.I) := by
  rw [inner_streamField_iter h₁ h₂ κ]
  obtain ⟨C, hC⟩ := stripDensity_bound h₁ h₂ κ
  have hin : ∀ ξ ∈ Ioo 0 ξL, ∫ θ in Ioo (-π) π, stripDensity κ Ψ₁ Ψ₂ (ξ + θ * Complex.I) =
      2 * ∫ θ in Ioo 0 π, stripDensity κ Ψ₁ Ψ₂ (ξ + θ * Complex.I) := by
    intro ξ hξ
    refine integral_Ioo_even (fun θ => ?_) ?_
    · have hc : ((ξ : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) = conj ((ξ : ℂ) + (θ : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp
      rw [hc, stripDensity_conj he₁ he₂]
    · have hm : Measurable fun θ : ℝ => stripDensity κ Ψ₁ Ψ₂ (ξ + θ * Complex.I) :=
        (measurable_stripDensity κ Ψ₁ Ψ₂).comp
          (measurable_const.add (Complex.continuous_ofReal.measurable.mul measurable_const))
      refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable C
        (ae_of_all _ fun θ => hC _ ?_)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, mul_one, add_zero, sub_self]
      exact hξ.1.le
  rw [setIntegral_congr_fun measurableSet_Ioo hin, integral_const_mul]
  ring

/-! ## Control -/

lemma ctrlStream_even (w : ℂ) : ctrlStream (conj w) = ctrlStream w := by
  simp [ctrlStream]

/-- Control: for the control stream, the inner-product identity with the `½` dropped is false
(the `½` is forced: `‖v‖² ≠ 0`). -/
theorem ctrl_inner_ne_strip (κ : ℝ) [Fact (0 < κ)] :
    inner ℂ (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ))
        (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ)) ≠
      ∫ w in halfStrip, stripDensity κ ctrlStream ctrlStream w := by
  intro hbad
  have hgood := inner_streamField_halfStrip ctrl_streamHyp ctrl_streamHyp κ
  have h0 : inner ℂ (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ))
      (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ)) = 0 := by
    rw [hgood] at hbad ⊢
    linear_combination (-1 : ℂ) * hbad
  rw [inner_self_eq_zero] at h0
  have h1 : ‖streamField ctrlStream 0 2 ctrl_streamHyp κ‖ = 0 := by
    rw [← VK.norm_toVκ, h0, norm_zero]
  exact ctrl_streamField_ne_zero κ (norm_eq_zero.1 h1)

/-- The even form applies to the control stream (its hypotheses are satisfiable). -/
theorem ctrl_inner_even (κ : ℝ) [Fact (0 < κ)] :
    inner ℂ (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ))
        (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ)) =
      ∫ ξ in Ioo (0 : ℝ) 2, ∫ θ in Ioo 0 π, stripDensity κ ctrlStream ctrlStream (ξ + θ * Complex.I) :=
  inner_streamField_even ctrl_streamHyp ctrl_streamHyp ctrlStream_even ctrlStream_even κ

end Karman.Wake

#print axioms Karman.Wake.StreamHyp.curlAt_liftStream
#print axioms Karman.Wake.StreamHyp.ae_curlAt_liftStream
#print axioms Karman.Wake.StreamHyp.curlOf_liftStream_apply
#print axioms Karman.Wake.vel_pair
#print axioms Karman.Wake.integral_dx_eq_halfStrip
#print axioms Karman.Wake.inner_streamField_halfStrip
#print axioms Karman.Wake.inner_streamField_rect
#print axioms Karman.Wake.inner_streamField_iter
#print axioms Karman.Wake.inner_streamField_even
#print axioms Karman.Wake.ctrl_inner_ne_strip
#print axioms Karman.Wake.ctrl_inner_even
