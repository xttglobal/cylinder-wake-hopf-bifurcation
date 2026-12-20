import Karman.MoveWeights
import Karman.MoveBounds

/-!
# The strain of a log-polar trial field through the flat strain

For a `StreamHyp` stream `Ψ` (a function of `w = ξ + iθ = log z`) and its trial field
`v = (streamField Ψ c₀ ξL h κ).val = 2^{-1/2} ∇^⊥ψ`, `ψ = liftStream Ψ c₀`, at a point `x` with
`toC x = e^w`:

  `2 Σ_{i,k} ‖symD v x i k‖² = ½ e^{−4ξ} (‖e‖² + ‖g‖²)`, `e = strainE Ψ w`, `g = strainG Ψ w`

(`strain_flat`), i.e. `√(2 Σ ‖symD‖²) = 2^{-1/2} e^{−2ξ} flatStrain Ψ w` (`strain_flat_sqrt`).
The only hypothesis beyond `StreamHyp` is that `DΨ = fderiv ℝ Ψ` is differentiable at `w`.
From it: `Dψ` is differentiable at `x` (`differentiableAt_fderiv_liftStream`; `ψ = Ψ ∘ (local log)`
near `x`), the Hessian of `ψ` at `x` is `D²ψ(x)(e_i, e_k) = D²Ψ(w)(a_i, a_k) − DΨ(w)(a_i a_k)` with
`a₀ = z⁻¹`, `a₁ = i z⁻¹` (`hess_eq`), `D²Ψ(w)` is symmetric (`second_derivative_symmetric`, `Ψ`
being differentiable everywhere), and the rest is algebra in `p + iq = z⁻¹`:
`H₀₁ = H₁₀ = (P e + Q g)/2`, `H₁₁ − H₀₀ = P g − Q e`, `P = p² − q²`, `Q = 2pq`, `P² + Q² = e^{−4ξ}`.

Trial streams (`trialPsi`): `DΨ` is differentiable at every point of every open cell
`MoveW.cell i c` (`i < 536`, `c < 49`), where the stream is a polynomial in `(ξ, θ)`
(`differentiableAt_fderiv_trialPsi`), and at the conjugate of such a point
(`differentiableAt_fderiv_trialPsi_conj`). For every stream with `Ψ ∘ conj = Ψ` (the trial streams,
`trialPsi_conj`), `flatVel` and `flatStrain` are even in `θ`, unconditionally (`flatVel_conj`,
`flatStrain_conj`). `trial_strain_flat` is the identity for the trial streams on the cells and their
mirror images.
-/

noncomputable section
namespace Karman.Wake.StrainFlat
open Set Filter Function
open scoped Topology ComplexConjugate
open Karman.Wake MoveW

/-! ## Linear algebra on `ℂ` as a real plane -/

/-- An `ℝ`-bilinear form on `ℂ` through its four values on `1, i`. -/
lemma bil_C (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (a u : ℂ) :
    B a u = (a.re : ℂ) * u.re * B 1 1 + (a.re : ℂ) * u.im * B 1 Complex.I +
      (a.im : ℂ) * u.re * B Complex.I 1 + (a.im : ℂ) * u.im * B Complex.I Complex.I := by
  have e1 := clm_apply_C (B.flip 1) a
  have e2 := clm_apply_C (B.flip Complex.I) a
  simp only [ContinuousLinearMap.flip_apply] at e1 e2
  rw [clm_apply_C (B a) u, e1, e2]
  ring

/-- `‖Pe + Qg‖² + ‖Pg − Qe‖² = (P² + Q²)(‖e‖² + ‖g‖²)` for real `P, Q`. -/
lemma norm_rot (P Q : ℝ) (e g : ℂ) :
    ‖(P : ℂ) * e + (Q : ℂ) * g‖ ^ 2 + ‖(P : ℂ) * g - (Q : ℂ) * e‖ ^ 2 =
      (P ^ 2 + Q ^ 2) * (‖e‖ ^ 2 + ‖g‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `d2` is the second derivative `fderiv (fderiv Ψ)` wherever `DΨ` is differentiable. -/
lemma d2_eq {Ψ : ℂ → ℂ} {w : ℂ} (hd : DifferentiableAt ℝ (fderiv ℝ Ψ) w) (a b : ℂ) :
    d2 Ψ a b w = fderiv ℝ (fderiv ℝ Ψ) w a b := by
  have e : fderiv ℝ (fun v => fderiv ℝ Ψ v b) w = (fderiv ℝ (fderiv ℝ Ψ) w).flip b := by
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const b w)).fderiv
    rw [this, ContinuousLinearMap.comp_zero, zero_add]
  rw [d2, e, ContinuousLinearMap.flip_apply]

/-! ## The planar Hessian through the flat one -/

section Hess
variable {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ}

/-- If `DΨ` is differentiable at `w` and `e^w = toC x`, then `Dψ` is differentiable at `x`. -/
lemma differentiableAt_fderiv_liftStream (h : StreamHyp Ψ c₀ ξL) {x : Point} {w : ℂ}
    (hw : Complex.exp w = toC x) (hd : DifferentiableAt ℝ (fderiv ℝ Ψ) w) :
    DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) x := by
  have hz : toC x ≠ 0 := by rw [← hw]; exact Complex.exp_ne_zero w
  have hmem : (toC x)⁻¹ * toC x ∈ Complex.slitPlane := by
    rw [inv_mul_cancel₀ hz]; exact Complex.one_mem_slitPlane
  have hcont : Continuous fun p : Point => (toC x)⁻¹ * toC p :=
    continuous_const.mul toC.continuous
  have hev : ∀ᶠ p in 𝓝 x, (toC x)⁻¹ * toC p ∈ Complex.slitPlane :=
    hcont.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hmem)
  have heq : fderiv ℝ (liftStream Ψ c₀) =ᶠ[𝓝 x] fun p =>
      ((fderiv ℝ Ψ (w + Complex.log ((toC x)⁻¹ * toC p))).comp
        (ContinuousLinearMap.mul ℝ ℂ (toC p)⁻¹)).comp (toC : Point →L[ℝ] ℂ) := by
    filter_upwards [hev] with p hp
    have hp0 : (toC x)⁻¹ * toC p ≠ 0 := Complex.slitPlane_ne_zero hp
    have hp1 : toC p ≠ 0 := right_ne_zero_of_mul hp0
    apply h.fderiv_liftStream_eq hp1
    rw [Complex.exp_add, hw, Complex.exp_log hp0, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have h1 : DifferentiableAt ℝ (fun p : Point => (toC x)⁻¹ * toC p) x :=
    toC.differentiableAt.const_mul _
  have h2 : DifferentiableAt ℝ Complex.log ((toC x)⁻¹ * toC x) :=
    (Complex.differentiableAt_log hmem).restrictScalars ℝ
  have hG : DifferentiableAt ℝ (fun p : Point => w + Complex.log ((toC x)⁻¹ * toC p)) x :=
    (DifferentiableAt.comp (g := Complex.log) x h2 h1).const_add w
  have hG0 : w + Complex.log ((toC x)⁻¹ * toC x) = w := by
    rw [inv_mul_cancel₀ hz, Complex.log_one, add_zero]
  have hA : DifferentiableAt ℝ
      (fun p : Point => fderiv ℝ Ψ (w + Complex.log ((toC x)⁻¹ * toC p))) x := by
    refine DifferentiableAt.comp x ?_ hG
    rw [hG0]; exact hd
  have hinv : DifferentiableAt ℝ (fun p : Point => (toC p)⁻¹) x :=
    toC.differentiableAt.inv hz
  have hB : DifferentiableAt ℝ (fun p : Point => ContinuousLinearMap.mul ℝ ℂ (toC p)⁻¹) x :=
    (ContinuousLinearMap.mul ℝ ℂ).differentiableAt.comp x hinv
  exact (hA.clm_comp hB).clm_comp (differentiableAt_const _)

/-- `D²ψ(x)(e^w a, e^w u) = D²Ψ(w)(a, u) − DΨ(w)(a u)` at `x = toC⁻¹(e^w)`. -/
lemma hess_eq (h : StreamHyp Ψ c₀ ξL) (w a u : ℂ)
    (hd : DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) (toC.symm (Complex.exp w))) :
    fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) (toC.symm (Complex.exp w))
        (toC.symm (Complex.exp w * a)) (toC.symm (Complex.exp w * u)) =
      fderiv ℝ (fderiv ℝ Ψ) w a u - fderiv ℝ Ψ w (a * u) := by
  rw [h.fderiv2_apply w a u hd, h.fderiv_apply_eq w (a * u), ← mul_assoc]
  exact (add_sub_cancel_left _ _).symm

lemma symm_axis0 (w : ℂ) : toC.symm (Complex.exp w * (Complex.exp w)⁻¹) = axis 0 := by
  rw [mul_inv_cancel₀ (Complex.exp_ne_zero w)]
  exact toC.symm_apply_eq.2 toC_axis0.symm

lemma symm_axis1 (w : ℂ) :
    toC.symm (Complex.exp w * (Complex.I * (Complex.exp w)⁻¹)) = axis 1 := by
  rw [mul_left_comm, mul_inv_cancel₀ (Complex.exp_ne_zero w), mul_one]
  exact toC.symm_apply_eq.2 toC_axis1.symm

end Hess

/-! ## The algebra of the entries -/

section Entries
variable (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ) (s : ℂ)

/-- The flat combinations `e = 2(Ψ_ξθ − Ψ_θ)`, `g = Ψ_θθ − Ψ_ξξ + 2Ψ_ξ` from `B = D²Ψ`, `L = DΨ`. -/
def eB : ℂ := 2 * (B 1 Complex.I - L Complex.I)
def gB : ℂ := B Complex.I Complex.I - B 1 1 + 2 * L 1
def PB : ℝ := s.re ^ 2 - s.im ^ 2
def QB : ℝ := 2 * s.re * s.im

variable {B}

lemma entry01 (hB : B Complex.I 1 = B 1 Complex.I) :
    B s (Complex.I * s) - L (s * (Complex.I * s)) =
      ((PB s : ℂ) * eB B L + (QB s : ℂ) * gB B L) / 2 := by
  rw [bil_C B, clm_apply_C L, hB, eB, gB, PB, QB]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  push_cast
  ring

lemma entry10 (hB : B Complex.I 1 = B 1 Complex.I) :
    B (Complex.I * s) s - L (Complex.I * s * s) =
      ((PB s : ℂ) * eB B L + (QB s : ℂ) * gB B L) / 2 := by
  rw [bil_C B, clm_apply_C L, hB, eB, gB, PB, QB]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  push_cast
  ring

lemma entry_diff (hB : B Complex.I 1 = B 1 Complex.I) :
    (B (Complex.I * s) (Complex.I * s) - L (Complex.I * s * (Complex.I * s))) -
        (B s s - L (s * s)) =
      (PB s : ℂ) * gB B L - (QB s : ℂ) * eB B L := by
  rw [bil_C B (Complex.I * s), bil_C B s, clm_apply_C L, clm_apply_C L (s * s), hB, eB, gB, PB, QB]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  push_cast
  ring

lemma PQ_sq : PB s ^ 2 + QB s ^ 2 = (s.re ^ 2 + s.im ^ 2) ^ 2 := by
  rw [PB, QB]; ring

end Entries

/-! ## The symmetric gradient of `c ∇^⊥ψ` -/

lemma partialD_curlOf (c : ℂ) {ψ : Point → ℂ} {x : Point}
    (hx : DifferentiableAt ℝ (fderiv ℝ ψ) x) (i k : Idx) :
    partialD i (curlOf c ψ) x k = c * (if k = 0 then fderiv ℝ (fderiv ℝ ψ) x (axis i) (axis 1)
      else -fderiv ℝ (fderiv ℝ ψ) x (axis i) (axis 0)) := by
  have hD : fderiv ℝ (curlOf c ψ) x = (curlCLM c).comp (fderiv ℝ (fderiv ℝ ψ) x) := by
    rw [curlOf_eq]
    exact ((curlCLM c).hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  rw [partialD, hD, ContinuousLinearMap.comp_apply, curlCLM_apply]

/-- `Σ ‖symD (c∇^⊥ψ)‖² = ‖c‖² (‖H₀₁‖² + ‖H₁₀‖² + ‖H₁₁ − H₀₀‖²/2)`. -/
lemma symD_sum (c : ℂ) {ψ : Point → ℂ} {x : Point} (hx : DifferentiableAt ℝ (fderiv ℝ ψ) x) :
    ∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (curlOf c ψ) x i k‖ ^ 2 =
      ‖c‖ ^ 2 * (‖fderiv ℝ (fderiv ℝ ψ) x (axis 0) (axis 1)‖ ^ 2 +
        ‖fderiv ℝ (fderiv ℝ ψ) x (axis 1) (axis 0)‖ ^ 2 +
        ‖fderiv ℝ (fderiv ℝ ψ) x (axis 1) (axis 1) - fderiv ℝ (fderiv ℝ ψ) x (axis 0) (axis 0)‖ ^ 2
          / 2) := by
  set H := fderiv ℝ (fderiv ℝ ψ) x
  have h10 : (1 : Idx) ≠ 0 := by decide
  have s00 : Move.Sym.symD (curlOf c ψ) x 0 0 = c * H (axis 0) (axis 1) := by
    rw [Move.Sym.symD, partialD_curlOf c hx, if_pos rfl]; ring
  have s11 : Move.Sym.symD (curlOf c ψ) x 1 1 = -(c * H (axis 1) (axis 0)) := by
    rw [Move.Sym.symD, partialD_curlOf c hx, if_neg h10]; ring
  have s01 : Move.Sym.symD (curlOf c ψ) x 0 1 =
      c * ((H (axis 1) (axis 1) - H (axis 0) (axis 0)) / 2) := by
    rw [Move.Sym.symD, partialD_curlOf c hx, partialD_curlOf c hx, if_neg h10, if_pos rfl]; ring
  have s10 : Move.Sym.symD (curlOf c ψ) x 1 0 =
      c * ((H (axis 1) (axis 1) - H (axis 0) (axis 0)) / 2) := by
    rw [Move.Sym.symD, partialD_curlOf c hx, partialD_curlOf c hx, if_neg h10, if_pos rfl]; ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, s00, s11, s01, s10, norm_neg,
    norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_two]
  ring

/-! ## The pointwise identity -/

lemma norm_inv_sqrt_two_sq : ‖((Real.sqrt 2 : ℂ))⁻¹‖ ^ 2 = 1 / 2 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

lemma normSq_inv_exp (w : ℂ) :
    ((Complex.exp w)⁻¹).re ^ 2 + ((Complex.exp w)⁻¹).im ^ 2 = Real.exp (-2 * w.re) := by
  have e1 : ((Complex.exp w)⁻¹).re ^ 2 + ((Complex.exp w)⁻¹).im ^ 2 =
      Complex.normSq (Complex.exp w)⁻¹ := by rw [Complex.normSq_apply]; ring
  rw [e1, Complex.normSq_inv, Complex.normSq_eq_norm_sq, Complex.norm_exp, pow_two,
    ← Real.exp_add, ← Real.exp_neg]
  ring_nf

variable {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ}

/-- **The strain of a log-polar trial field.** For a `StreamHyp` stream `Ψ`, a point `x` with
`toC x = e^w`, and `DΨ` differentiable at `w`:
`2 Σ_{i,k} ‖symD v x i k‖² = ½ e^{−4 Re w} (‖strainE Ψ w‖² + ‖strainG Ψ w‖²)`,
`v = (streamField Ψ c₀ ξL h κ).val`. -/
theorem strain_flat (h : StreamHyp Ψ c₀ ξL) (κ : ℝ) {x : Point} {w : ℂ}
    (hw : Complex.exp w = toC x) (hd : DifferentiableAt ℝ (fderiv ℝ Ψ) w) :
    2 * ∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (streamField Ψ c₀ ξL h κ).val x i k‖ ^ 2 =
      (1 / 2) * Real.exp (-4 * w.re) * (‖strainE Ψ w‖ ^ 2 + ‖strainG Ψ w‖ ^ 2) := by
  have hdx := differentiableAt_fderiv_liftStream h hw hd
  have hx : toC.symm (Complex.exp w) = x := by rw [hw, toC.symm_apply_apply]
  subst hx
  have hB : fderiv ℝ (fderiv ℝ Ψ) w Complex.I 1 = fderiv ℝ (fderiv ℝ Ψ) w 1 Complex.I :=
    second_derivative_symmetric (f := Ψ) (fun y => (h.diff y).hasFDerivAt) hd.hasFDerivAt
      Complex.I 1
  have h01 := hess_eq h w (Complex.exp w)⁻¹ (Complex.I * (Complex.exp w)⁻¹) hdx
  have h10 := hess_eq h w (Complex.I * (Complex.exp w)⁻¹) (Complex.exp w)⁻¹ hdx
  have h00 := hess_eq h w (Complex.exp w)⁻¹ (Complex.exp w)⁻¹ hdx
  have h11 := hess_eq h w (Complex.I * (Complex.exp w)⁻¹) (Complex.I * (Complex.exp w)⁻¹) hdx
  rw [symm_axis0, symm_axis1] at h01 h10
  rw [symm_axis0] at h00
  rw [symm_axis1] at h11
  have hE : strainE Ψ w = eB (fderiv ℝ (fderiv ℝ Ψ) w) (fderiv ℝ Ψ w) := by
    rw [strainE, d2_eq hd, eB, dθ]
  have hG : strainG Ψ w = gB (fderiv ℝ (fderiv ℝ Ψ) w) (fderiv ℝ Ψ w) := by
    rw [strainG, d2_eq hd, d2_eq hd, gB, dξ]
  rw [streamField_val, symD_sum _ hdx, h01, h10, h00, h11, entry01 _ _ hB, entry10 _ _ hB,
    entry_diff _ _ hB, norm_inv_sqrt_two_sq, norm_div, Complex.norm_two, hE, hG]
  have hR := norm_rot (PB (Complex.exp w)⁻¹) (QB (Complex.exp w)⁻¹)
    (eB (fderiv ℝ (fderiv ℝ Ψ) w) (fderiv ℝ Ψ w)) (gB (fderiv ℝ (fderiv ℝ Ψ) w) (fderiv ℝ Ψ w))
  have hP := PQ_sq (Complex.exp w)⁻¹
  have hX := normSq_inv_exp w
  have h4 : Real.exp (-4 * w.re) = Real.exp (-2 * w.re) ^ 2 := by
    rw [pow_two, ← Real.exp_add]; ring_nf
  rw [h4, ← hX, ← hP]
  linear_combination (1 / 2 : ℝ) * hR

/-- The same identity as moduli: `√(2 Σ ‖symD‖²) = 2^{-1/2} e^{−2 Re w} flatStrain Ψ w`. -/
theorem strain_flat_sqrt (h : StreamHyp Ψ c₀ ξL) (κ : ℝ) {x : Point} {w : ℂ}
    (hw : Complex.exp w = toC x) (hd : DifferentiableAt ℝ (fderiv ℝ Ψ) w) :
    Real.sqrt (2 * ∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (streamField Ψ c₀ ξL h κ).val x i k‖ ^ 2) =
      (Real.sqrt 2)⁻¹ * Real.exp (-2 * w.re) * flatStrain Ψ w := by
  have h4 : Real.exp (-4 * w.re) = Real.exp (-2 * w.re) ^ 2 := by
    rw [pow_two, ← Real.exp_add]; ring_nf
  rw [strain_flat h κ hw hd, h4, flatStrain,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / 2 * Real.exp (-2 * w.re) ^ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_sq (Real.exp_pos _).le,
    one_div, Real.sqrt_inv]

/-! ## Evenness in `θ` -/

section Conj
variable (hc : ∀ w, Ψ (conj w) = Ψ w)
include hc

lemma fderiv_conj (w : ℂ) :
    fderiv ℝ Ψ (conj w) = (fderiv ℝ Ψ w).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  have e : Ψ ∘ Complex.conjCLE = Ψ := funext fun v => hc v
  have := Complex.conjCLE.comp_right_fderiv (f := Ψ) (x := conj w)
  rw [e] at this
  rw [this, Complex.conjCLE_apply, Complex.conj_conj]

lemma dξ_conj (w : ℂ) : dξ Ψ (conj w) = dξ Ψ w := by
  rw [dξ, dξ, fderiv_conj hc, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one]

lemma dθ_conj (w : ℂ) : dθ Ψ (conj w) = -dθ Ψ w := by
  rw [dθ, dθ, fderiv_conj hc, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.conj_I, map_neg]

lemma d2_conj (a b w : ℂ) : d2 Ψ a b (conj w) = d2 Ψ (conj a) (conj b) w := by
  have e : (fun v => fderiv ℝ Ψ v b) = (fun v => fderiv ℝ Ψ v (conj b)) ∘ Complex.conjCLE := by
    funext v
    rw [Function.comp_apply, Complex.conjCLE_apply, fderiv_conj hc v,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.conj_conj]
  rw [d2, d2, e, Complex.conjCLE.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conjCLE_apply,
    Complex.conj_conj]

omit hc in
lemma d2_neg_left (a b w : ℂ) : d2 Ψ (-a) b w = -d2 Ψ a b w := by
  rw [d2, d2, map_neg]

omit hc in
lemma d2_neg_right (a b w : ℂ) : d2 Ψ a (-b) w = -d2 Ψ a b w := by
  have e : (fun v => fderiv ℝ Ψ v (-b)) = fun v => -fderiv ℝ Ψ v b := funext fun v => map_neg _ _
  rw [d2, d2, e, fderiv_fun_neg, neg_apply]

lemma strainE_conj (w : ℂ) : strainE Ψ (conj w) = -strainE Ψ w := by
  rw [strainE, strainE, d2_conj hc, dθ_conj hc, map_one, Complex.conj_I, d2_neg_right]
  ring

lemma strainG_conj (w : ℂ) : strainG Ψ (conj w) = strainG Ψ w := by
  rw [strainG, strainG, d2_conj hc, d2_conj hc, dξ_conj hc, map_one, Complex.conj_I, d2_neg_left,
    d2_neg_right, neg_neg]

theorem flatVel_conj (w : ℂ) : flatVel Ψ (conj w) = flatVel Ψ w := by
  rw [flatVel, flatVel, dξ_conj hc, dθ_conj hc, norm_neg]

theorem flatStrain_conj (w : ℂ) : flatStrain Ψ (conj w) = flatStrain Ψ w := by
  rw [flatStrain, flatStrain, strainE_conj hc, strainG_conj hc, norm_neg]

theorem differentiableAt_fderiv_conj {w : ℂ} (hd : DifferentiableAt ℝ (fderiv ℝ Ψ) w) :
    DifferentiableAt ℝ (fderiv ℝ Ψ) (conj w) := by
  have e : fderiv ℝ Ψ = fun v =>
      (fderiv ℝ Ψ (Complex.conjCLE v)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    funext v
    have := fderiv_conj hc (conj v)
    rw [Complex.conj_conj] at this
    rw [Complex.conjCLE_apply]
    exact this
  rw [e]
  have h1 : DifferentiableAt ℝ (fderiv ℝ Ψ ∘ Complex.conjCLE) (conj w) := by
    refine DifferentiableAt.comp (conj w) ?_ Complex.conjCLE.differentiableAt
    rw [Complex.conjCLE_apply, Complex.conj_conj]
    exact hd
  exact h1.clm_comp (differentiableAt_const _)

end Conj

/-! ## The trial streams -/

section Trial
open TrialStream Karman.Hermite1D Karman.TrialAngular

theorem contDiff_hev : ∀ l : List ℝ, ContDiff ℝ 2 (hev l)
  | [] => by
      have e : hev [] = fun _ => (0 : ℝ) := funext fun _ => rfl
      rw [e]; exact contDiff_const
  | c :: cs => by
      have e : hev (c :: cs) = fun s => c + s * hev cs s := funext fun _ => rfl
      rw [e]; exact contDiff_const.add (contDiff_id.mul (contDiff_hev cs))

theorem contDiff_shapeH (α : ℕ) (h : ℝ) : ContDiff ℝ 2 (shapeH α h) := by
  have e : shapeH α h = fun s => mult α h * hev (coef α) s :=
    funext fun s => by rw [shapeH, shape_eq_hev]
  rw [e]; exact contDiff_const.mul (contDiff_hev _)

/-- The cell polynomial of `trialPsi_cell` with `ρθ = θ` (the cell lies in `0 < θ < π`). -/
def cellPoly (x : ℕ → ℂ) (i c : ℕ) (w : ℂ) : ℂ :=
  ∑ α ∈ Finset.range 8, ∑ β ∈ Finset.range 8,
    coefAt x (localDof i α) (localDof c β) *
      ((shapeH α (hk bx i) ((w.re - bx i) / hk bx i) *
        shapeH β (hk θk c) ((w.im - θk c) / hk θk c) : ℝ) : ℂ)

theorem contDiff_cellPoly (x : ℕ → ℂ) (i c : ℕ) : ContDiff ℝ 2 (cellPoly x i c) := by
  unfold cellPoly
  refine ContDiff.sum fun α _ => ContDiff.sum fun β _ => contDiff_const.mul ?_
  refine Complex.ofRealCLM.contDiff.comp (ContDiff.mul ?_ ?_)
  · exact (contDiff_shapeH α _).comp ((Complex.reCLM.contDiff.sub contDiff_const).div_const _)
  · exact (contDiff_shapeH β _).comp ((Complex.imCLM.contDiff.sub contDiff_const).div_const _)

theorem isOpen_cell (i c : ℕ) : IsOpen (cell i c) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem trialPsi_eq_cellPoly (x : ℕ → ℂ) {i c : ℕ} (hi : i < 536) (hc : c < 49) {w : ℂ}
    (hw : w ∈ cell i c) : trialPsi x w = cellPoly x i c w := by
  obtain ⟨hre, him⟩ := hw
  have h0 : 0 ≤ θk c := by
    have := t_mono θk_strict (Nat.zero_le c) (by omega : c ≤ 49)
    rwa [θk_zero] at this
  have hπ : θk (c + 1) ≤ Real.pi := by
    have := t_mono θk_strict (by omega : c + 1 ≤ 49) le_rfl
    rwa [θk_last] at this
  have him' : w.im ∈ Ioo (θk c) (θk (c + 1)) := him
  have hrho : rho w.im = w.im := by
    rw [rho_eq_abs (by linarith [him'.1, Real.pi_pos]) (by linarith [him'.2]),
      abs_of_nonneg (by linarith [him'.1])]
  have hφ : rho w.im ∈ Icc (θk c) (θk (c + 1)) := by
    rw [hrho]; exact Ioo_subset_Icc_self him'
  rw [trialPsi_cell x hi hc (Ioo_subset_Icc_self hre) hφ, hrho, cellPoly]

/-- **On every open cell, `DΨ` of a trial stream is differentiable.** -/
theorem differentiableAt_fderiv_trialPsi (x : ℕ → ℂ) {i c : ℕ} (hi : i < 536) (hc : c < 49)
    {w : ℂ} (hw : w ∈ cell i c) : DifferentiableAt ℝ (fderiv ℝ (trialPsi x)) w := by
  have hev : trialPsi x =ᶠ[𝓝 w] cellPoly x i c :=
    Filter.eventually_of_mem ((isOpen_cell i c).mem_nhds hw)
      fun v hv => trialPsi_eq_cellPoly x hi hc hv
  have hD : ContDiff ℝ 1 (fderiv ℝ (cellPoly x i c)) :=
    (contDiff_cellPoly x i c).fderiv_right (by norm_num)
  exact ((hD.differentiable (by norm_num)) w).congr_of_eventuallyEq hev.fderiv

theorem trialPsi_conj (x : ℕ → ℂ) (w : ℂ) : trialPsi x (conj w) = trialPsi x w := by
  rw [trialPsi, trialPsi, Complex.conj_re, Complex.conj_im, rho_neg]

/-- **At the mirror image of a cell point, `DΨ` of a trial stream is differentiable.** -/
theorem differentiableAt_fderiv_trialPsi_conj (x : ℕ → ℂ) {i c : ℕ} (hi : i < 536) (hc : c < 49)
    {w : ℂ} (hw : w ∈ cell i c) : DifferentiableAt ℝ (fderiv ℝ (trialPsi x)) (conj w) :=
  differentiableAt_fderiv_conj (trialPsi_conj x) (differentiableAt_fderiv_trialPsi x hi hc hw)

theorem trial_flatVel_conj (x : ℕ → ℂ) (w : ℂ) :
    flatVel (trialPsi x) (conj w) = flatVel (trialPsi x) w :=
  flatVel_conj (trialPsi_conj x) w

theorem trial_flatStrain_conj (x : ℕ → ℂ) (w : ℂ) :
    flatStrain (trialPsi x) (conj w) = flatStrain (trialPsi x) w :=
  flatStrain_conj (trialPsi_conj x) w

/-- **The strain identity for the trial streams** at every point `p = e^w` with `w` in an open cell
or the mirror image of one. -/
theorem trial_strain_flat (x : ℕ → ℂ) (κ : ℝ) {i c : ℕ} (hi : i < 536) (hc : c < 49)
    {p : Point} {w : ℂ} (hw : Complex.exp w = toC p) (hcell : w ∈ cell i c ∨ conj w ∈ cell i c) :
    2 * ∑ j : Idx, ∑ k : Idx,
        ‖Move.Sym.symD (streamField (trialPsi x) (x 0) TrialStream.ξL (trial_streamHyp x) κ).val p j k‖ ^ 2 =
      (1 / 2) * Real.exp (-4 * w.re) *
        (‖strainE (trialPsi x) w‖ ^ 2 + ‖strainG (trialPsi x) w‖ ^ 2) := by
  refine strain_flat (trial_streamHyp x) κ hw ?_
  rcases hcell with h | h
  · exact differentiableAt_fderiv_trialPsi x hi hc h
  · have := differentiableAt_fderiv_trialPsi_conj x hi hc h
    rwa [Complex.conj_conj] at this

end Trial

end Karman.Wake.StrainFlat

#print axioms Karman.Wake.StrainFlat.strain_flat
#print axioms Karman.Wake.StrainFlat.strain_flat_sqrt
#print axioms Karman.Wake.StrainFlat.differentiableAt_fderiv_trialPsi
#print axioms Karman.Wake.StrainFlat.differentiableAt_fderiv_trialPsi_conj
#print axioms Karman.Wake.StrainFlat.trial_flatVel_conj
#print axioms Karman.Wake.StrainFlat.trial_flatStrain_conj
#print axioms Karman.Wake.StrainFlat.trial_strain_flat
