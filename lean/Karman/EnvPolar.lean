import Karman.BaseLipGlobal
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Polar entries of the perturbation velocity and its derivatives

For a stream Ψ with Ψ(y) = y₂ + p(log|y|, arccos(y₁/|y|)) near a point x with x₂ > 0 and p C² at
the image of x, the perturbation velocity u = (∂₂Ψ − 1, −∂₁Ψ) and its first derivatives are given at x
by the five polar entries of p (c = x₁/r, s = x₂/r, A = p_ξθ − p_θ, D = p_ξξ − p_ξ, E = p_θθ + p_ξ):
  r u₀ = c p_θ + s p_ξ,  r u₁ = s p_θ − c p_ξ,
  r² ∂₀u₀ = (c² − s²)A + sc(D − E) = −r² ∂₁u₁,  r² ∂₁u₀ = 2scA + s²D + c²E,  r² ∂₀u₁ = 2scA − c²D − s²E.
Index 0 is the first coordinate. The chart is (log|y|, arg y), which equals (log r, arccos(y₁/r)) for y₂ > 0.
-/
noncomputable section
namespace Karman.Wake.EnvPolar
open Filter VK.DriftStrain
open scoped Topology

/-- y ↦ y₁ + i y₂. -/
def zc : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap

lemma zc_apply (y : ℝ × ℝ) : zc y = ⟨y.1, y.2⟩ := rfl

/-- The chart y ↦ (log|y|, arg y) = (Re log z, Im log z). -/
def chart (y : ℝ × ℝ) : ℝ × ℝ := ((Complex.log (zc y)).re, (Complex.log (zc y)).im)

/-- Its derivative: v ↦ (Re(z⁻¹ v), Im(z⁻¹ v)). -/
def chartD (y : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Complex.reCLM.prod Complex.imCLM).comp
    ((ContinuousLinearMap.toSpanSingleton ℂ (zc y)⁻¹).restrictScalars ℝ |>.comp zc)

lemma normSq_zc (y : ℝ × ℝ) : Complex.normSq (zc y) = y.1 ^ 2 + y.2 ^ 2 := by
  rw [zc_apply, Complex.normSq_mk]; ring

lemma chartD_apply (y v : ℝ × ℝ) :
    chartD y v = ((y.1 * v.1 + y.2 * v.2) / (y.1 ^ 2 + y.2 ^ 2),
      (y.1 * v.2 - y.2 * v.1) / (y.1 ^ 2 + y.2 ^ 2)) := by
  have h := normSq_zc y
  simp only [chartD, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.prod_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  rw [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, h]
  simp only [zc_apply]
  ext <;> simp only <;> ring

lemma zc_slit {y : ℝ × ℝ} (hy : 0 < y.2) : zc y ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr (by rw [zc_apply]; exact hy.ne'))

lemma hasFDerivAt_chart {y : ℝ × ℝ} (hy : 0 < y.2) : HasFDerivAt chart (chartD y) y := by
  have hl : HasFDerivAt (fun y => Complex.log (zc y))
      (((ContinuousLinearMap.toSpanSingleton ℂ (zc y)⁻¹).restrictScalars ℝ).comp zc) y :=
    ((Complex.hasStrictDerivAt_log (zc_slit hy)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp y
      zc.hasFDerivAt
  exact (Complex.reCLM.prod Complex.imCLM).hasFDerivAt.comp y hl

/-- The program's chart agrees with `chart` in the upper half plane. -/
lemma chart_eq {y : ℝ × ℝ} (hy : 0 < y.2) :
    (Real.log (radius y), Real.arccos (y.1 / radius y)) = chart y := by
  have hn : ‖zc y‖ = radius y := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, zc_apply]; rfl
  have hz : zc y ≠ 0 := fun h => by
    have := congrArg Complex.im h; rw [zc_apply] at this; simp at this; linarith
  simp only [chart, Complex.log_re, Complex.log_im, hn]
  rw [Complex.arg_of_im_nonneg_of_ne_zero (by rw [zc_apply]; exact hy.le) hz, hn, zc_apply]

/-! ## The derivative of the chart's derivative -/

/-- (a y₁ + b y₂)/|y|². -/
def quot (a b : ℝ) (y : ℝ × ℝ) : ℝ := (a * y.1 + b * y.2) / (y.1 ^ 2 + y.2 ^ 2)

/-- The derivative of `quot a b` at x. -/
def quotD (a b : ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (((a * (x.1 ^ 2 + x.2 ^ 2) - 2 * x.1 * (a * x.1 + b * x.2)) / (x.1 ^ 2 + x.2 ^ 2) ^ 2) •
      ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (((b * (x.1 ^ 2 + x.2 ^ 2) - 2 * x.2 * (a * x.1 + b * x.2)) / (x.1 ^ 2 + x.2 ^ 2) ^ 2) •
      ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma quotD_apply (a b : ℝ) (x v : ℝ × ℝ) : quotD a b x v =
    (a * (x.1 ^ 2 + x.2 ^ 2) - 2 * x.1 * (a * x.1 + b * x.2)) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 * v.1 +
    (b * (x.1 ^ 2 + x.2 ^ 2) - 2 * x.2 * (a * x.1 + b * x.2)) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 * v.2 := by
  simp [quotD]

lemma rho_pos {x : ℝ × ℝ} (hx : 0 < x.2) : 0 < x.1 ^ 2 + x.2 ^ 2 := by positivity

lemma hasFDerivAt_quot (a b : ℝ) {x : ℝ × ℝ} (hx : 0 < x.2) :
    HasFDerivAt (quot a b) (quotD a b x) x := by
  have hρ := rho_pos hx
  have hn : HasFDerivAt (fun y : ℝ × ℝ => a * y.1 + b * y.2)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    ((hasFDerivAt_fst).const_mul a).add ((hasFDerivAt_snd).const_mul b)
  have hd : HasFDerivAt (fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2)
      ((2 * x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).mul (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
    refine ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [pow_two]
    · ext <;> simp <;> ring
  have hi := (hasDerivAt_inv hρ.ne').comp_hasFDerivAt x hd
  refine ((hn.mul hi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · simp [quot, div_eq_mul_inv]
  · ext <;> simp [quotD] <;> field_simp <;> ring

/-- chartD y w = (quot w₁ w₂ y, quot w₂ (−w₁) y). -/
lemma chartD_eq_quot (y w : ℝ × ℝ) : chartD y w = (quot w.1 w.2 y, quot w.2 (-w.1) y) := by
  rw [chartD_apply]; simp only [quot]; ext <;> simp only <;> ring

lemma hasFDerivAt_chartD_apply (w : ℝ × ℝ) {x : ℝ × ℝ} (hx : 0 < x.2) :
    HasFDerivAt (fun y => chartD y w) ((quotD w.1 w.2 x).prod (quotD w.2 (-w.1) x)) x := by
  have e : (fun y => chartD y w) = fun y => (quot w.1 w.2 y, quot w.2 (-w.1) y) :=
    funext fun y => chartD_eq_quot y w
  rw [e]
  exact (hasFDerivAt_quot _ _ hx).prodMk (hasFDerivAt_quot _ _ hx)

/-! ## The stream near x -/

/-- The point (log r, arccos(x₁/r)) at which p is evaluated. -/
def q₀ (x : ℝ × ℝ) : ℝ × ℝ := (Real.log (radius x), Real.arccos (x.1 / radius x))

lemma chart_q₀ {y : ℝ × ℝ} (hy : 0 < y.2) : chart y = q₀ y := (chart_eq hy).symm

section
variable {Ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

lemma near_first (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ Ψ y v = v.2 + fderiv ℝ p (chart y) (chartD y v) := by
  have h2 : ∀ᶠ y in 𝓝 x, 0 < y.2 := (isOpen_lt continuous_const continuous_snd).mem_nhds hx
  have hΨ' : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (chart y) := by
    filter_upwards [hΨ, h2] with y hy hy2
    rw [hy, q₀, chart_eq hy2]
  have hpx : ContDiffAt ℝ 2 p (chart x) := by rw [← chart_eq hx]; exact hp
  have hpev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 p (chart y) :=
    (hasFDerivAt_chart hx).continuousAt.tendsto.eventually (hpx.eventually (by simp))
  filter_upwards [hΨ'.eventually_nhds, hpev, h2] with y hy hpy hy2 v
  have hd : HasFDerivAt (fun z : ℝ × ℝ => z.2 + p (chart z))
      (ContinuousLinearMap.snd ℝ ℝ ℝ + (fderiv ℝ p (chart y)).comp (chartD y)) y :=
    hasFDerivAt_snd.add ((hpy.differentiableAt (by norm_num)).hasFDerivAt.comp y (hasFDerivAt_chart hy2))
  rw [(hd.congr_of_eventuallyEq hy).fderiv]
  simp

end

/-! ## Second order -/

lemma lin2 (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) : L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have e : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma bil2 (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (a b c d : ℝ) :
    B (a, b) (c, d) = a * c * B (1, 0) (1, 0) + a * d * B (1, 0) (0, 1) +
      b * c * B (0, 1) (1, 0) + b * d * B (0, 1) (0, 1) := by
  have e : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [e, map_add, map_smul, map_smul, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, lin2 (B (1, 0)), lin2 (B (0, 1)), smul_eq_mul, smul_eq_mul]
  ring

section
variable {Ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

lemma hasFDerivAt_V (w : ℝ × ℝ) (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x)) :
    HasFDerivAt (fun y => fderiv ℝ p (chart y) (chartD y w))
      ((fderiv ℝ p (q₀ x)).comp ((quotD w.1 w.2 x).prod (quotD w.2 (-w.1) x)) +
        ((fderiv ℝ (fderiv ℝ p) (q₀ x)).comp (chartD x)).flip (chartD x w)) x := by
  have hpx : ContDiffAt ℝ 2 p (chart x) := by rw [← chart_eq hx]; exact hp
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ p) (chart x) := hpx.fderiv_right (by norm_num)
  have hc : HasFDerivAt (fun y => fderiv ℝ p (chart y))
      ((fderiv ℝ (fderiv ℝ p) (chart x)).comp (chartD x)) x :=
    (h1.differentiableAt (by norm_num)).hasFDerivAt.comp x (hasFDerivAt_chart hx)
  have h := hc.clm_apply (hasFDerivAt_chartD_apply w hx)
  rw [← chart_eq hx] at h
  exact h

/-- ∂ᵥ of y ↦ Dp(chart y)(chartD y w) at x, in coordinates. -/
lemma fderiv_V (w v : ℝ × ℝ) (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x)) :
    fderiv ℝ (fun y => fderiv ℝ p (chart y) (chartD y w)) x v =
      fderiv ℝ p (q₀ x) (quotD w.1 w.2 x v, quotD w.2 (-w.1) x v) +
        fderiv ℝ (fderiv ℝ p) (q₀ x) (chartD x v) (chartD x w) := by
  rw [(hasFDerivAt_V w hx hp).fderiv]
  simp

end

/-! ## The perturbation velocity and the five polar entries -/

/-- u = (∂₂Ψ − 1, −∂₁Ψ), written as `baseFlow` writes it. -/
def pert (Ψ : Point → ℝ) (y : Point) (i : Idx) : ℝ :=
  if i = 0 then fderiv ℝ Ψ y (0, 1) - 1 else -fderiv ℝ Ψ y (1, 0)

/-- U = e₁ + u. -/
def field (Ψ : Point → ℝ) (y : Point) (k : Idx) : ℝ := e₁ k + pert Ψ y k

lemma baseFlow_eq (l : ℝ) : baseFlow l = pert (baseStream l) := rfl

lemma centreField_eq (l : ℝ) : centreField l = field (baseStream l) := rfl

section
variable (p : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
/-- p_ξ, p_θ, p_ξξ, p_ξθ, p_θθ at q (ξ the first variable, θ the second). -/
def pX : ℝ := fderiv ℝ p q (1, 0)
def pT : ℝ := fderiv ℝ p q (0, 1)
def pXX : ℝ := fderiv ℝ (fderiv ℝ p) q (1, 0) (1, 0)
def pXT : ℝ := fderiv ℝ (fderiv ℝ p) q (1, 0) (0, 1)
def pTT : ℝ := fderiv ℝ (fderiv ℝ p) q (0, 1) (0, 1)
/-- The program's A = P_ξθ − P_θ, D = P_ξξ − P_ξ, E = P_θθ + P_ξ. -/
def eA : ℝ := pXT p q - pT p q
def eD : ℝ := pXX p q - pX p q
def eE : ℝ := pTT p q + pX p q
end

section
variable {Ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

lemma pert0_near (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    (fun y => pert Ψ y 0) =ᶠ[𝓝 x] fun y => fderiv ℝ p (chart y) (chartD y (0, 1)) := by
  filter_upwards [near_first hx hp hΨ] with y hy
  simp [pert, hy]

lemma pert1_near (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    (fun y => pert Ψ y 1) =ᶠ[𝓝 x] fun y => -fderiv ℝ p (chart y) (chartD y (1, 0)) := by
  filter_upwards [near_first hx hp hΨ] with y hy
  simp [pert, hy]

lemma hasFDerivAt_pert0 (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    HasFDerivAt (fun y => pert Ψ y 0)
      ((fderiv ℝ p (q₀ x)).comp ((quotD (0 : ℝ) 1 x).prod (quotD 1 (-0 : ℝ) x)) +
        ((fderiv ℝ (fderiv ℝ p) (q₀ x)).comp (chartD x)).flip (chartD x (0, 1))) x :=
  (hasFDerivAt_V (0, 1) hx hp).congr_of_eventuallyEq (pert0_near hx hp hΨ)

lemma hasFDerivAt_pert1 (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    HasFDerivAt (fun y => pert Ψ y 1)
      (-((fderiv ℝ p (q₀ x)).comp ((quotD (1 : ℝ) 0 x).prod (quotD 0 (-1 : ℝ) x)) +
        ((fderiv ℝ (fderiv ℝ p) (q₀ x)).comp (chartD x)).flip (chartD x (1, 0)))) x :=
  (hasFDerivAt_V (1, 0) hx hp).neg.congr_of_eventuallyEq (pert1_near hx hp hΨ)

lemma radius_sq (x : ℝ × ℝ) : radius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma radius_pos (hx : 0 < x.2) : 0 < radius x := Real.sqrt_pos.2 (rho_pos hx)

/-- r u₀ = c p_θ + s p_ξ. -/
theorem radius_mul_pert0 (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    radius x * pert Ψ x 0 =
      x.1 / radius x * pT p (q₀ x) + x.2 / radius x * pX p (q₀ x) := by
  have e := (pert0_near hx hp hΨ).self_of_nhds
  simp only at e
  rw [e, chartD_apply, chart_q₀ hx, lin2]
  simp only [pX, pT]
  generalize fderiv ℝ p (q₀ x) (1, 0) = a
  generalize fderiv ℝ p (q₀ x) (0, 1) = b
  have hr := radius_pos hx
  rw [← radius_sq]
  field_simp
  ring

/-- r u₁ = s p_θ − c p_ξ. -/
theorem radius_mul_pert1 (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    radius x * pert Ψ x 1 =
      x.2 / radius x * pT p (q₀ x) - x.1 / radius x * pX p (q₀ x) := by
  have e := (pert1_near hx hp hΨ).self_of_nhds
  simp only at e
  rw [e, chartD_apply, chart_q₀ hx, lin2]
  simp only [pX, pT]
  generalize fderiv ℝ p (q₀ x) (1, 0) = a
  generalize fderiv ℝ p (q₀ x) (0, 1) = b
  have hr := radius_pos hx
  rw [← radius_sq]
  field_simp
  ring


lemma symm_q₀ (hp : ContDiffAt ℝ 2 p (q₀ x)) :
    fderiv ℝ (fderiv ℝ p) (q₀ x) (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ p) (q₀ x) (1, 0) (0, 1) :=
  hp.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

lemma fderiv_pert0 (v : ℝ × ℝ) (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    fderiv ℝ (fun y => pert Ψ y 0) x v =
      fderiv ℝ p (q₀ x) (quotD 0 1 x v, quotD 1 (-0) x v) +
        fderiv ℝ (fderiv ℝ p) (q₀ x) (chartD x v) (chartD x (0, 1)) := by
  rw [(pert0_near hx hp hΨ).fderiv_eq, fderiv_V (0, 1) v hx hp]

lemma fderiv_pert1 (v : ℝ × ℝ) (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    fderiv ℝ (fun y => pert Ψ y 1) x v =
      -(fderiv ℝ p (q₀ x) (quotD 1 0 x v, quotD 0 (-1) x v) +
        fderiv ℝ (fderiv ℝ p) (q₀ x) (chartD x v) (chartD x (1, 0))) := by
  rw [(pert1_near hx hp hΨ).fderiv_eq, fderiv_fun_neg, _root_.neg_apply,
    fderiv_V (1, 0) v hx hp]

/-- r² ∂₀u₀ = (c² − s²)A + sc(D − E). -/
theorem rsq_d0_pert0 (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    radius x ^ 2 * partialD 0 (fun y => pert Ψ y 0) x =
      ((x.1 / radius x) ^ 2 - (x.2 / radius x) ^ 2) * eA p (q₀ x) +
        x.2 / radius x * (x.1 / radius x) * (eD p (q₀ x) - eE p (q₀ x)) := by
  have hax : axis 0 = ((1 : ℝ), (0 : ℝ)) := rfl
  rw [partialD, hax, fderiv_pert0 _ hx hp hΨ, lin2, bil2, symm_q₀ hp]
  simp only [quotD_apply, chartD_apply]
  simp only [eA, eD, eE, pX, pT, pXX, pXT, pTT]
  generalize fderiv ℝ p (q₀ x) (1, 0) = a
  generalize fderiv ℝ p (q₀ x) (0, 1) = b
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (1, 0) (1, 0) = d11
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (1, 0) (0, 1) = d12
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (0, 1) (0, 1) = d22
  have hr := radius_pos hx
  rw [← radius_sq]
  field_simp
  linear_combination (b) * radius_sq x

/-- r² ∂₁u₀ = 2scA + s²D + c²E. -/
theorem rsq_d1_pert0 (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    radius x ^ 2 * partialD 1 (fun y => pert Ψ y 0) x =
      2 * (x.2 / radius x) * (x.1 / radius x) * eA p (q₀ x) +
        (x.2 / radius x) ^ 2 * eD p (q₀ x) + (x.1 / radius x) ^ 2 * eE p (q₀ x) := by
  have hax : axis 1 = ((0 : ℝ), (1 : ℝ)) := rfl
  rw [partialD, hax, fderiv_pert0 _ hx hp hΨ, lin2, bil2, symm_q₀ hp]
  simp only [quotD_apply, chartD_apply]
  simp only [eA, eD, eE, pX, pT, pXX, pXT, pTT]
  generalize fderiv ℝ p (q₀ x) (1, 0) = a
  generalize fderiv ℝ p (q₀ x) (0, 1) = b
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (1, 0) (1, 0) = d11
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (1, 0) (0, 1) = d12
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (0, 1) (0, 1) = d22
  have hr := radius_pos hx
  rw [← radius_sq]
  field_simp
  linear_combination (a) * radius_sq x

/-- r² ∂₀u₁ = 2scA − c²D − s²E. -/
theorem rsq_d0_pert1 (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    radius x ^ 2 * partialD 0 (fun y => pert Ψ y 1) x =
      2 * (x.2 / radius x) * (x.1 / radius x) * eA p (q₀ x) -
        (x.1 / radius x) ^ 2 * eD p (q₀ x) - (x.2 / radius x) ^ 2 * eE p (q₀ x) := by
  have hax : axis 0 = ((1 : ℝ), (0 : ℝ)) := rfl
  rw [partialD, hax, fderiv_pert1 _ hx hp hΨ, lin2, bil2, symm_q₀ hp]
  simp only [quotD_apply, chartD_apply]
  simp only [eA, eD, eE, pX, pT, pXX, pXT, pTT]
  generalize fderiv ℝ p (q₀ x) (1, 0) = a
  generalize fderiv ℝ p (q₀ x) (0, 1) = b
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (1, 0) (1, 0) = d11
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (1, 0) (0, 1) = d12
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (0, 1) (0, 1) = d22
  have hr := radius_pos hx
  rw [← radius_sq]
  field_simp
  linear_combination (-a) * radius_sq x

/-- r² ∂₁u₁ = −((c² − s²)A + sc(D − E)) = −r² ∂₀u₀. -/
theorem rsq_d1_pert1 (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    radius x ^ 2 * partialD 1 (fun y => pert Ψ y 1) x =
      -(((x.1 / radius x) ^ 2 - (x.2 / radius x) ^ 2) * eA p (q₀ x) +
        x.2 / radius x * (x.1 / radius x) * (eD p (q₀ x) - eE p (q₀ x))) := by
  have hax : axis 1 = ((0 : ℝ), (1 : ℝ)) := rfl
  rw [partialD, hax, fderiv_pert1 _ hx hp hΨ, lin2, bil2, symm_q₀ hp]
  simp only [quotD_apply, chartD_apply]
  simp only [eA, eD, eE, pX, pT, pXX, pXT, pTT]
  generalize fderiv ℝ p (q₀ x) (1, 0) = a
  generalize fderiv ℝ p (q₀ x) (0, 1) = b
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (1, 0) (1, 0) = d11
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (1, 0) (0, 1) = d12
  generalize fderiv ℝ (fderiv ℝ p) (q₀ x) (0, 1) (0, 1) = d22
  have hr := radius_pos hx
  rw [← radius_sq]
  field_simp
  linear_combination (b) * radius_sq x
end

/-! ## The program's five entries and the three quantities of the envelope -/

section
variable (p : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
/-- c = x₁/r, s = x₂/r. -/
def cc : ℝ := x.1 / radius x
def ss : ℝ := x.2 / radius x
/-- The five polar entries (program's order): r u₀, r u₁, r² ∂₀u₀, r² ∂₁u₀, r² ∂₀u₁. -/
def ent1 : ℝ := cc x * pT p (q₀ x) + ss x * pX p (q₀ x)
def ent2 : ℝ := ss x * pT p (q₀ x) - cc x * pX p (q₀ x)
def ent3 : ℝ := (cc x ^ 2 - ss x ^ 2) * eA p (q₀ x) + ss x * cc x * (eD p (q₀ x) - eE p (q₀ x))
def ent4 : ℝ := 2 * ss x * cc x * eA p (q₀ x) + ss x ^ 2 * eD p (q₀ x) + cc x ^ 2 * eE p (q₀ x)
def ent5 : ℝ := 2 * ss x * cc x * eA p (q₀ x) - cc x ^ 2 * eD p (q₀ x) - ss x ^ 2 * eE p (q₀ x)
end

lemma cos_q₀ (x : ℝ × ℝ) (hx : 0 < x.2) : Real.cos (q₀ x).2 = cc x := by
  have hr := radius_pos hx
  have h1 : |x.1| ≤ radius x := by
    rw [radius]; exact Real.abs_le_sqrt (by nlinarith)
  rw [q₀, cc, Real.cos_arccos]
  · rw [le_div_iff₀ hr]; linarith [neg_abs_le x.1]
  · rw [div_le_iff₀ hr]; linarith [le_abs_self x.1]

lemma sin_q₀ (x : ℝ × ℝ) (hx : 0 < x.2) : Real.sin (q₀ x).2 = ss x := by
  have hr := radius_pos hx
  have h2 := radius_sq x
  rw [q₀, ss, Real.sin_arccos]
  have e : 1 - (x.1 / radius x) ^ 2 = (x.2 / radius x) ^ 2 := by
    field_simp; linarith
  rw [e, Real.sqrt_sq (div_nonneg hx.le hr.le)]

section
variable {Ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

lemma partialD_field (i k : Idx) (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    partialD i (field Ψ) x k = partialD i (fun y => pert Ψ y k) x := by
  have hd : ∀ k : Idx, DifferentiableAt ℝ (fun y => field Ψ y k) x := by
    intro k
    fin_cases k
    · exact (differentiableAt_const _).add (hasFDerivAt_pert0 hx hp hΨ).differentiableAt
    · exact (differentiableAt_const _).add (hasFDerivAt_pert1 hx hp hΨ).differentiableAt
  have e : field Ψ = fun y k => field Ψ y k := rfl
  rw [partialD, e, fderiv_pi hd]
  simp only [ContinuousLinearMap.pi_apply, field, fderiv_const_add, partialD]

/-- r² times the four partials of U = e₁ + u, as the program's entries. -/
theorem field_partials (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    radius x ^ 2 * partialD 0 (field Ψ) x 0 = ent3 p x ∧
    radius x ^ 2 * partialD 1 (field Ψ) x 0 = ent4 p x ∧
    radius x ^ 2 * partialD 0 (field Ψ) x 1 = ent5 p x ∧
    radius x ^ 2 * partialD 1 (field Ψ) x 1 = -ent3 p x := by
  simp only [partialD_field _ _ hx hp hΨ]
  exact ⟨rsq_d0_pert0 hx hp hΨ, rsq_d1_pert0 hx hp hΨ, rsq_d0_pert1 hx hp hΨ,
    rsq_d1_pert1 hx hp hΨ⟩

/-- The velocity: U₀ = 1 + ent1/r, U₁ = ent2/r, so |U|² = (1 + ent1/r)² + (ent2/r)². -/
theorem field_sq (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    field Ψ x 0 = 1 + ent1 p x / radius x ∧ field Ψ x 1 = ent2 p x / radius x ∧
    field Ψ x 0 ^ 2 + field Ψ x 1 ^ 2 = (1 + ent1 p x / radius x) ^ 2 + (ent2 p x / radius x) ^ 2 := by
  have hr := radius_pos hx
  have h0 : field Ψ x 0 = 1 + ent1 p x / radius x := by
    have := radius_mul_pert0 hx hp hΨ
    simp only [field, e₁, ent1, cc, ss, if_true]
    rw [← this]; field_simp
  have h1 : field Ψ x 1 = ent2 p x / radius x := by
    have := radius_mul_pert1 hx hp hΨ
    simp only [field, e₁, one_ne_zero, if_false, ent2, cc, ss, zero_add]
    rw [← this]; field_simp
  exact ⟨h0, h1, by rw [h0, h1]⟩

/-- The curl: curl U = ∂₀U₁ − ∂₁U₀ = (ent5 − ent4)/r² = −(p_ξξ + p_θθ)/r². -/
theorem curl_field (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    curlB (field Ψ) x = (ent5 p x - ent4 p x) / radius x ^ 2 ∧
    curlB (field Ψ) x = -(pXX p (q₀ x) + pTT p (q₀ x)) / radius x ^ 2 := by
  obtain ⟨-, h4, h5, -⟩ := field_partials hx hp hΨ
  have hr := radius_pos hx
  have hcs : cc x ^ 2 + ss x ^ 2 = 1 := by
    simp only [cc, ss]; field_simp; rw [radius_sq]
  have e1 : curlB (field Ψ) x = (ent5 p x - ent4 p x) / radius x ^ 2 := by
    rw [curlB, ← h4, ← h5]; field_simp
  refine ⟨e1, ?_⟩
  rw [e1]
  congr 1
  simp only [ent4, ent5, eD, eE]
  linear_combination (-(pXX p (q₀ x)) - pTT p (q₀ x)) * hcs

/-- The strain: r² E = [[ent3, (ent4 + ent5)/2], [(ent4 + ent5)/2, −ent3]]. -/
theorem strain_field (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) :
    radius x ^ 2 * strain (field Ψ) x 0 0 = ent3 p x ∧
    radius x ^ 2 * strain (field Ψ) x 0 1 = (ent4 p x + ent5 p x) / 2 ∧
    radius x ^ 2 * strain (field Ψ) x 1 0 = (ent4 p x + ent5 p x) / 2 ∧
    radius x ^ 2 * strain (field Ψ) x 1 1 = -ent3 p x := by
  obtain ⟨h3, h4, h5, h6⟩ := field_partials hx hp hΨ
  simp only [strain]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h3]; ring
  · rw [← h4, ← h5]; ring
  · rw [← h4, ← h5]; ring
  · rw [← h6]; ring

/-- −z·Mz ≤ (√(a² + m²)/r²)|z|² for M = [[a, m], [m, −a]]/r². -/
lemma quad_le {M : Idx → Idx → ℝ} {a m R : ℝ} (hR : 0 < R) (h00 : M 0 0 = a / R) (h01 : M 0 1 = m / R)
    (h10 : M 1 0 = m / R) (h11 : M 1 1 = -a / R) (z : Idx → ℝ) :
    -(∑ k : Idx, ∑ i : Idx, M k i * z k * z i) ≤ Real.sqrt (a ^ 2 + m ^ 2) / R * (z 0 ^ 2 + z 1 ^ 2) := by
  simp only [Fin.sum_univ_two, h00, h01, h10, h11]
  set Q := a * (z 0 ^ 2 - z 1 ^ 2) + 2 * m * (z 0 * z 1)
  have hQ : |Q| ≤ Real.sqrt (a ^ 2 + m ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by
    have hN : 0 ≤ z 0 ^ 2 + z 1 ^ 2 := by positivity
    rw [← Real.sqrt_sq hN, ← Real.sqrt_mul (by positivity)]
    apply Real.abs_le_sqrt
    have : (a ^ 2 + m ^ 2) * (z 0 ^ 2 + z 1 ^ 2) ^ 2 - Q ^ 2 =
        (a * (2 * (z 0 * z 1)) - m * (z 0 ^ 2 - z 1 ^ 2)) ^ 2 := by ring
    nlinarith [sq_nonneg (a * (2 * (z 0 * z 1)) - m * (z 0 ^ 2 - z 1 ^ 2))]
  have e : -(a / R * z 0 * z 0 + m / R * z 0 * z 1 + (m / R * z 1 * z 0 + -a / R * z 1 * z 1)) =
      -Q / R := by
    simp only [Q]; field_simp; ring
  rw [e, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hR.le
  linarith [neg_abs_le Q]

/-- The bound the envelope uses: −z·Ez ≤ (√(ent3² + ((ent4 + ent5)/2)²)/r²)|z|²
(the largest eigenvalue of the trace-free symmetric matrix r²E is this square root). -/
theorem neg_strain_le (hx : 0 < x.2) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 + p (q₀ y)) (z : Idx → ℝ) :
    -(∑ k : Idx, ∑ i : Idx, strain (field Ψ) x k i * z k * z i) ≤
      Real.sqrt (ent3 p x ^ 2 + ((ent4 p x + ent5 p x) / 2) ^ 2) / radius x ^ 2 *
        (z 0 ^ 2 + z 1 ^ 2) := by
  obtain ⟨h00, h01, h10, h11⟩ := strain_field hx hp hΨ
  have hr2 : 0 < radius x ^ 2 := by have := radius_pos hx; positivity
  refine quad_le hr2 ?_ ?_ ?_ ?_ z
  · rw [← h00, mul_div_cancel_left₀ _ hr2.ne']
  · rw [← h01, mul_div_cancel_left₀ _ hr2.ne']
  · rw [← h10, mul_div_cancel_left₀ _ hr2.ne']
  · rw [← h11, mul_div_cancel_left₀ _ hr2.ne']

end

/-! ## The lower half plane, by the reflection R(y₁, y₂) = (y₁, −y₂)

There Ψ = y₂ − p(log r, arccos(y₁/r)) (the sign of `baseStream` for y₂ < 0); Ψ̃ = −Ψ∘R is of the upper form at Rx,
u₀ = ũ₀∘R, u₁ = −ũ₁∘R, and the entries at x are those of p at Rx with the signs below. -/

/-- R(y₁, y₂) = (y₁, −y₂). -/
def R : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ)

@[simp] lemma R_apply (y : ℝ × ℝ) : R y = (y.1, -y.2) := rfl

lemma R_R (y : ℝ × ℝ) : R (R y) = y := by simp

lemma radius_R (y : ℝ × ℝ) : radius (R y) = radius y := by simp [radius]

lemma q₀_R (y : ℝ × ℝ) : q₀ (R y) = q₀ y := by unfold q₀; rw [radius_R]; rfl

lemma cc_R (y : ℝ × ℝ) : cc (R y) = cc y := by unfold cc; rw [radius_R]; rfl

lemma ss_R (y : ℝ × ℝ) : ss (R y) = -ss y := by
  unfold ss; rw [radius_R]; show -y.2 / radius y = -(y.2 / radius y); ring

/-- Ψ̃ = −Ψ∘R. -/
def reflS (Ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := -Ψ (R z)

lemma fderiv_comp_R {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ × ℝ → F) (y v : ℝ × ℝ) :
    fderiv ℝ (fun z => g (R z)) y v = fderiv ℝ g (R y) (R v) := by
  have h := R.comp_right_fderiv (f := g) (x := y)
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] F => L v) h

lemma fderiv_reflS (Ψ : ℝ × ℝ → ℝ) (y v : ℝ × ℝ) :
    fderiv ℝ Ψ y v = -fderiv ℝ (reflS Ψ) (R y) (R v) := by
  have e : Ψ = fun y => -(reflS Ψ (R y)) := funext fun y => by simp [reflS]
  conv_lhs => rw [e]
  rw [fderiv_fun_neg]
  exact congrArg Neg.neg (fderiv_comp_R (reflS Ψ) y v)

lemma pert0_reflS (Ψ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : pert Ψ y 0 = pert (reflS Ψ) (R y) 0 := by
  have h := fderiv_reflS Ψ y (0, 1)
  simp only [R_apply] at h
  have e : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by simp
  rw [e, map_neg, neg_neg] at h
  simp [pert, h]

lemma pert1_reflS (Ψ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : pert Ψ y 1 = -pert (reflS Ψ) (R y) 1 := by
  have h := fderiv_reflS Ψ y (1, 0)
  simp only [R_apply, neg_zero] at h
  simp [pert, h]

section
variable {Ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

lemma reflS_near (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 - p (q₀ y)) :
    ∀ᶠ z in 𝓝 (R x), reflS Ψ z = z.2 + p (q₀ z) := by
  have ht : Tendsto R (𝓝 (R x)) (𝓝 x) := by
    have := R.continuous.tendsto (R x); rwa [R_R] at this
  filter_upwards [ht.eventually hΨ] with z hz
  rw [reflS, hz, q₀_R]; simp only [R_apply]; ring

lemma partialD_field_lower (i k : Idx) (hx : x.2 < 0) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 - p (q₀ y)) :
    partialD i (field Ψ) x k = partialD i (fun y => pert Ψ y k) x := by
  have hRx : 0 < (R x).2 := by simp; linarith
  have hpR : ContDiffAt ℝ 2 p (q₀ (R x)) := by rw [q₀_R]; exact hp
  have hΨR := reflS_near hΨ
  have hd0 : DifferentiableAt ℝ (fun y => field Ψ y 0) x := by
    have e : (fun y => field Ψ y 0) = fun y => e₁ 0 + pert (reflS Ψ) (R y) 0 :=
      funext fun y => by simp only [field]; rw [pert0_reflS]
    rw [e]
    refine (differentiableAt_const _).add ?_
    exact (hasFDerivAt_pert0 hRx hpR hΨR).differentiableAt.comp x R.differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y => field Ψ y 1) x := by
    have e : (fun y => field Ψ y 1) = fun y => e₁ 1 + -pert (reflS Ψ) (R y) 1 :=
      funext fun y => by simp only [field]; rw [pert1_reflS]
    rw [e]
    refine (differentiableAt_const _).add ?_
    exact ((hasFDerivAt_pert1 hRx hpR hΨR).differentiableAt.comp x R.differentiableAt).neg
  have hd : ∀ k : Idx, DifferentiableAt ℝ (fun y => field Ψ y k) x := Fin.forall_fin_two.2 ⟨hd0, hd1⟩
  have e : field Ψ = fun y k => field Ψ y k := rfl
  rw [partialD, e, fderiv_pi hd]
  simp only [ContinuousLinearMap.pi_apply, field, fderiv_const_add, partialD]

/-- Lower half plane: r² times the four partials of U, as the program's entries of p at Rx. -/
theorem field_partials_lower (hx : x.2 < 0) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 - p (q₀ y)) :
    radius x ^ 2 * partialD 0 (field Ψ) x 0 = ent3 p (R x) ∧
    radius x ^ 2 * partialD 1 (field Ψ) x 0 = -ent4 p (R x) ∧
    radius x ^ 2 * partialD 0 (field Ψ) x 1 = -ent5 p (R x) ∧
    radius x ^ 2 * partialD 1 (field Ψ) x 1 = -ent3 p (R x) := by
  have hRx : 0 < (R x).2 := by simp; linarith
  have hpR : ContDiffAt ℝ 2 p (q₀ (R x)) := by rw [q₀_R]; exact hp
  obtain ⟨h3, h4, h5, h6⟩ := field_partials hRx hpR (reflS_near hΨ)
  rw [radius_R] at h3 h4 h5 h6
  simp only [partialD_field_lower _ _ hx hp hΨ]
  have e0 : (fun y => pert Ψ y 0) = fun y => pert (reflS Ψ) (R y) 0 :=
    funext fun y => pert0_reflS Ψ y
  have e1 : (fun y => pert Ψ y 1) = fun y => -pert (reflS Ψ) (R y) 1 :=
    funext fun y => pert1_reflS Ψ y
  have hR0 : R (axis 0) = axis 0 := by simp [axis]
  have hR1 : R (axis 1) = -axis 1 := by simp [axis]
  simp only [partialD_field _ _ hRx hpR (reflS_near hΨ)] at h3 h4 h5 h6
  simp only [partialD] at h3 h4 h5 h6 ⊢
  have c0 := fderiv_comp_R (fun y => pert (reflS Ψ) y 0) x
  have c1 := fderiv_comp_R (fun y => pert (reflS Ψ) y 1) x
  rw [e0, e1, fderiv_fun_neg, _root_.neg_apply, _root_.neg_apply,
    c0, c0, c1, c1, hR0, hR1, map_neg, map_neg]
  refine ⟨h3, ?_, ?_, ?_⟩
  · rw [← h4]; ring
  · rw [← h5]; ring
  · rw [← h6]; ring

theorem field_sq_lower (hx : x.2 < 0) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 - p (q₀ y)) :
    field Ψ x 0 = 1 + ent1 p (R x) / radius x ∧ field Ψ x 1 = -(ent2 p (R x) / radius x) ∧
    field Ψ x 0 ^ 2 + field Ψ x 1 ^ 2 =
      (1 + ent1 p (R x) / radius x) ^ 2 + (ent2 p (R x) / radius x) ^ 2 := by
  have hRx : 0 < (R x).2 := by simp; linarith
  have hpR : ContDiffAt ℝ 2 p (q₀ (R x)) := by rw [q₀_R]; exact hp
  obtain ⟨h0, h1, -⟩ := field_sq hRx hpR (reflS_near hΨ)
  rw [radius_R] at h0 h1
  have g0 : field Ψ x 0 = field (reflS Ψ) (R x) 0 := by simp only [field]; rw [pert0_reflS]
  have g1 : field Ψ x 1 = -field (reflS Ψ) (R x) 1 := by
    simp only [field]; rw [pert1_reflS]; simp [e₁]
  rw [g0, g1, h0, h1]
  exact ⟨rfl, rfl, by ring⟩

theorem curl_field_lower (hx : x.2 < 0) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 - p (q₀ y)) :
    curlB (field Ψ) x = -(ent5 p (R x) - ent4 p (R x)) / radius x ^ 2 ∧
    curlB (field Ψ) x = (pXX p (q₀ x) + pTT p (q₀ x)) / radius x ^ 2 := by
  have hRx : 0 < (R x).2 := by simp; linarith
  have hpR : ContDiffAt ℝ 2 p (q₀ (R x)) := by rw [q₀_R]; exact hp
  obtain ⟨-, h4, h5, -⟩ := field_partials_lower hx hp hΨ
  obtain ⟨-, c2⟩ := curl_field hRx hpR (reflS_near hΨ)
  obtain ⟨c1, -⟩ := curl_field hRx hpR (reflS_near hΨ)
  have hr := radius_pos hRx
  rw [radius_R] at hr c1 c2
  have e1 : curlB (field Ψ) x = -(ent5 p (R x) - ent4 p (R x)) / radius x ^ 2 := by
    rw [curlB, ← neg_neg (partialD 0 (field Ψ) x 1)]
    rw [show -partialD 0 (field Ψ) x 1 = ent5 p (R x) / radius x ^ 2 by
      rw [← neg_neg (ent5 p (R x)), ← h5]; field_simp]
    rw [show partialD 1 (field Ψ) x 0 = -ent4 p (R x) / radius x ^ 2 by rw [← h4]; field_simp]
    ring
  refine ⟨e1, ?_⟩
  rw [e1, neg_div, ← c1, c2, q₀_R]; ring

theorem strain_field_lower (hx : x.2 < 0) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 - p (q₀ y)) :
    radius x ^ 2 * strain (field Ψ) x 0 0 = ent3 p (R x) ∧
    radius x ^ 2 * strain (field Ψ) x 0 1 = -((ent4 p (R x) + ent5 p (R x)) / 2) ∧
    radius x ^ 2 * strain (field Ψ) x 1 0 = -((ent4 p (R x) + ent5 p (R x)) / 2) ∧
    radius x ^ 2 * strain (field Ψ) x 1 1 = -ent3 p (R x) := by
  obtain ⟨h3, h4, h5, h6⟩ := field_partials_lower hx hp hΨ
  simp only [strain]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h3]; ring
  · linear_combination h4 / 2 + h5 / 2
  · linear_combination h4 / 2 + h5 / 2
  · rw [← h6]; ring

theorem neg_strain_le_lower (hx : x.2 < 0) (hp : ContDiffAt ℝ 2 p (q₀ x))
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = y.2 - p (q₀ y)) (z : Idx → ℝ) :
    -(∑ k : Idx, ∑ i : Idx, strain (field Ψ) x k i * z k * z i) ≤
      Real.sqrt (ent3 p (R x) ^ 2 + ((ent4 p (R x) + ent5 p (R x)) / 2) ^ 2) / radius x ^ 2 *
        (z 0 ^ 2 + z 1 ^ 2) := by
  have hRx : 0 < (R x).2 := by simp; linarith
  obtain ⟨h00, h01, h10, h11⟩ := strain_field_lower hx hp hΨ
  have hr2 : 0 < radius x ^ 2 := by have := radius_pos hRx; rw [radius_R] at this; positivity
  have e : ((ent4 p (R x) + ent5 p (R x)) / 2) ^ 2 = (-((ent4 p (R x) + ent5 p (R x)) / 2)) ^ 2 := by
    ring
  rw [e]
  refine quad_le hr2 ?_ ?_ ?_ ?_ z
  · rw [← h00, mul_div_cancel_left₀ _ hr2.ne']
  · rw [← h01, mul_div_cancel_left₀ _ hr2.ne']
  · rw [← h10, mul_div_cancel_left₀ _ hr2.ne']
  · rw [← h11, mul_div_cancel_left₀ _ hr2.ne']

end

/-! ## The hypothesis on `baseStream`, off the disc and off the axis -/

lemma radius_continuous : Continuous radius :=
  ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt

/-- Upper half plane: `baseStream l` = y₂ + p(q₀ y) near x, with p(ξ, θ) = `Base.matched l ξ θ`. -/
lemma baseStream_near_upper (l : ℝ) {x : ℝ × ℝ} (hr : 1 < radius x) (hx : 0 < x.2) :
    ∀ᶠ y in 𝓝 x, baseStream l y = y.2 + (fun q : ℝ × ℝ => Base.matched l q.1 q.2) (q₀ y) := by
  filter_upwards [(isOpen_lt continuous_const radius_continuous).mem_nhds hr,
    (isOpen_lt continuous_const continuous_snd).mem_nhds hx] with y hy1 hy2
  have h1 : ¬ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ≤ 1 := not_le.2 hy1
  simp only [baseStream, h1, if_false, not_lt.2 hy2.le, q₀, radius]

/-- Lower half plane: `baseStream l` = y₂ − p(q₀ y) near x. -/
lemma baseStream_near_lower (l : ℝ) {x : ℝ × ℝ} (hr : 1 < radius x) (hx : x.2 < 0) :
    ∀ᶠ y in 𝓝 x, baseStream l y = y.2 - (fun q : ℝ × ℝ => Base.matched l q.1 q.2) (q₀ y) := by
  filter_upwards [(isOpen_lt continuous_const radius_continuous).mem_nhds hr,
    (isOpen_lt continuous_snd continuous_const).mem_nhds hx] with y hy1 hy2
  have h1 : ¬ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ≤ 1 := not_le.2 hy1
  simp only [baseStream, h1, if_false, hy2, if_true, q₀, radius]
  ring

end Karman.Wake.EnvPolar
#print axioms Karman.Wake.EnvPolar.field_partials
#print axioms Karman.Wake.EnvPolar.strain_field
#print axioms Karman.Wake.EnvPolar.neg_strain_le
#print axioms Karman.Wake.EnvPolar.curl_field
#print axioms Karman.Wake.EnvPolar.field_sq
#print axioms Karman.Wake.EnvPolar.field_partials_lower
#print axioms Karman.Wake.EnvPolar.neg_strain_le_lower
#print axioms Karman.Wake.EnvPolar.curl_field_lower
#print axioms Karman.Wake.EnvPolar.field_sq_lower
