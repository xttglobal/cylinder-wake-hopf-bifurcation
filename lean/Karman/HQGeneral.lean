import Karman.HQOrth

/-! # The H/Q orthogonality at every κ > 0 and in both parities (factorisation FS2)

`notes/lean/factorisation-spec.md`, items 7–8 and §5. `hq_test` (HQOrth.lean) proves
`⟪em w, flatFeature (e^{ξ}H, (H_ξ − Q_θ)/√κ, (H_θ + Q_ξ)/√κ)⟫ = 0` at κ = `rotKappa 1` only and only for the
even-parity extension built into `flatFeature`. Here:

* `hqPk κ H Q` is that triple with `√κ` in place of `sk` (`hqPk_rot`: at κ = `rotKappa 1` it is
  `hqP progField H Q`).
* `flatFeatureFull` is the parity-free flat feature map: it reads a triple on the full strip
  `θ = Im log z ∈ (−π, π]`, with no reflection and no sign. `flatEvenExt F` (F₀, F₁ even, F₂ odd) and
  `flatOddExt F` (F₀, F₁ odd, F₂ even) extend a half-strip triple; `flatFeature_eq_full`:
  `flatFeature F = flatFeatureFull (flatEvenExt F)`, and the odd-sector map is
  `flatFeatureO F := flatFeatureFull (flatOddExt F)`.
* `hq_test_full`: for `H, Q` Lipschitz and `2πi`-periodic, with NO parity hypothesis,
  `⟪em w, flatFeatureFull (hqPk κ H Q)⟫ = 0` for every trial field `w` and every κ > 0; `hq_orth_full`
  for every `x ∈ V_κ` (density).
* Even parity (`hq_test_k`, `hq_orth_k`): the statement of `hq_test` at every κ > 0 (H, Q even, Q = 0 where
  `sin (Im w) = 0`, i.e. τ = 0 on the axis). Odd parity (`hq_test_odd_k`, `hq_orth_odd_k`): `flatFeatureO`,
  with H, Q even as functions on ℂ (the half-strip values), H = 0 where `sin (Im w) = 0` (σ = 0 on the axis);
  the odd extension of H (`HQ.oddExt H`) is what enters the full-strip statement.
  Both are corollaries of `hq_test_full`: off the axis the extended triple agrees with `hqPk` of
  `(H, HQ.oddExt Q)` (even) resp. `(HQ.oddExt H, Q)` (odd) (`even_slots`, `odd_slots`, by the fold lemmas
  `auxDξ_abs`, `auxDθ_abs`, `auxDξ_oddExt`, `auxDθ_oddExt` of HQOrth), and the axis is a null set.

κ enters the proof only through the factor `√κ` (in `hqPk` and in `em`'s velocity slot `√κ ι`), which
cancels in the pointwise identity; nothing else depends on κ. The plane identity `plane_zero`, the chain
rule (`deriv_ξ`, `deriv_θ`) and the integrand `hqIntegrand` are reused from HQOrth unchanged.

Design comparison (spec item 8):
(i) a direct odd copy (`flatFeatureO` with its own `hq_vel_pt`, `hq_curl_pt` and assembly) duplicates
  HQOrth §4 and §6 with the sign cases moved (about 150 lines per parity), and repeats for every further
  parity statement (`em_streamField`, `inner_flatFeature`);
(ii, chosen) one full-strip proof (pointwise identities without sign cases, about 120 lines) plus one
  slot lemma and two lines of assembly per parity (about 40 lines each): shorter, and the parity logic sits
  only in `flatEvenExt`/`flatOddExt`.

Control: `controls/HQGeneralFail.lean`.
-/

noncomputable section
namespace Karman.Wake
namespace Stress
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Real NNReal

/-! ## 1. The parity-free flat feature map and the parity extensions -/

/-- Curl slot of `flatFeatureFull`: `−c |z|⁻¹ F₀(ξ, θ)`, `ξ + iθ = log z` (principal). -/
def curlFnFull (F : Flat) (x : Point) : ℂ :=
  -c2 * ((‖toC x‖⁻¹ : ℝ) : ℂ) * F 0 (lp x).re (lp x).im

/-- Velocity slots of `flatFeatureFull`: `c (−(z⁻¹)_im F₁ + (z⁻¹)_re F₂, −((z⁻¹)_re F₁ + (z⁻¹)_im F₂))`. -/
def velFnFull (F : Flat) (x : Point) : EuclideanSpace ℂ Idx :=
  WithLp.toLp 2 ![
    c2 * (-(((toC x)⁻¹.im : ℝ) : ℂ) * F 1 (lp x).re (lp x).im +
      (((toC x)⁻¹.re : ℝ) : ℂ) * F 2 (lp x).re (lp x).im),
    -c2 * ((((toC x)⁻¹.re : ℝ) : ℂ) * F 1 (lp x).re (lp x).im +
      (((toC x)⁻¹.im : ℝ) : ℂ) * F 2 (lp x).re (lp x).im)]

/-- Both representatives of `flatFeatureFull F` are in L²(Ω). -/
abbrev FL2Full (F : Flat) : Prop := MemLp (curlFnFull F) 2 dx ∧ MemLp (velFnFull F) 2 dx

/-- **The parity-free flat feature map**: a triple on the full strip, read at `log z` without reflection. -/
def flatFeatureFull (F : Flat) : VK.Feature :=
  haveI := Classical.propDecidable
  if h : FL2Full F then WithLp.toLp 2 (h.1.toLp _, h.2.toLp _) else 0

lemma flatFeatureFull_of {F : Flat} (h : FL2Full F) :
    flatFeatureFull F = WithLp.toLp 2 (h.1.toLp _, h.2.toLp _) := by
  rw [flatFeatureFull, dif_pos h]

/-- `−1` for `θ < 0`, `1` otherwise (`sgnIm (ξ + iθ)`). -/
def sgnR (θ : ℝ) : ℂ := if θ < 0 then -1 else 1

lemma sgnR_mul_self (θ : ℝ) : sgnR θ * sgnR θ = 1 := by
  unfold sgnR; split_ifs <;> norm_num

/-- Even-parity extension of a half-strip triple: `F₀, F₁` even, `F₂` odd across the axis. -/
def flatEvenExt (F : Flat) : Flat :=
  ![fun ξ θ => F 0 ξ |θ|, fun ξ θ => F 1 ξ |θ|, fun ξ θ => sgnR θ * F 2 ξ |θ|]

/-- Odd-parity extension of a half-strip triple: `F₀, F₁` odd, `F₂` even across the axis. -/
def flatOddExt (F : Flat) : Flat :=
  ![fun ξ θ => sgnR θ * F 0 ξ |θ|, fun ξ θ => sgnR θ * F 1 ξ |θ|, fun ξ θ => F 2 ξ |θ|]

/-- **The odd-sector flat feature map.** -/
def flatFeatureO (F : Flat) : VK.Feature := flatFeatureFull (flatOddExt F)

lemma curlFn_eq_full (F : Flat) : curlFn F = curlFnFull (flatEvenExt F) := by
  funext x; rfl

lemma velFn_eq_full (F : Flat) : velFn F = velFnFull (flatEvenExt F) := by
  funext x; rfl

lemma fl2_iff_full (F : Flat) : FL2 F ↔ FL2Full (flatEvenExt F) :=
  ⟨fun h => ⟨by rw [← curlFn_eq_full]; exact h.1, by rw [← velFn_eq_full]; exact h.2⟩,
    fun h => ⟨by rw [curlFn_eq_full]; exact h.1, by rw [velFn_eq_full]; exact h.2⟩⟩

/-- **`flatFeature` is the full-strip map of the even extension.** -/
theorem flatFeature_eq_full (F : Flat) : flatFeature F = flatFeatureFull (flatEvenExt F) := by
  by_cases h : FL2 F
  · have h' : FL2Full (flatEvenExt F) := (fl2_iff_full F).1 h
    rw [flatFeature_of h, flatFeatureFull_of h']
    congr 1
  · have h' : ¬ FL2Full (flatEvenExt F) := fun h' => h ((fl2_iff_full F).2 h')
    rw [flatFeature, dif_neg h, flatFeatureFull, dif_neg h']

/-- `flatFeatureFull` depends only on the a.e. classes of its representatives. -/
lemma flatFeatureFull_congr {F G : Flat} (h0 : curlFnFull F =ᵐ[dx] curlFnFull G)
    (h1 : velFnFull F =ᵐ[dx] velFnFull G) : flatFeatureFull F = flatFeatureFull G := by
  by_cases hF : FL2Full F
  · have hG : FL2Full G := ⟨hF.1.ae_eq h0, hF.2.ae_eq h1⟩
    rw [flatFeatureFull_of hF, flatFeatureFull_of hG]
    rw [MemLp.toLp_congr hF.1 hG.1 h0, MemLp.toLp_congr hF.2 hG.2 h1]
  · have hG : ¬ FL2Full G := fun hG => hF ⟨hG.1.ae_eq h0.symm, hG.2.ae_eq h1.symm⟩
    rw [flatFeatureFull, dif_neg hF, flatFeatureFull, dif_neg hG]

/-- Two triples agree in all three slots at `(ξ, θ)`. -/
def AgreeAt (F G : Flat) (ξ θ : ℝ) : Prop :=
  F 0 ξ θ = G 0 ξ θ ∧ F 1 ξ θ = G 1 ξ θ ∧ F 2 ξ θ = G 2 ξ θ

/-- Off the axis, `0 < |Im log z| < π`. -/
lemma lp_im_bounds {x : Point} (hx2 : x.2 ≠ 0) : 0 < |(lp x).im| ∧ |(lp x).im| < π := by
  have him : (toC x).im ≠ 0 := by rw [toC_im]; exact hx2
  have hθ0 : (lp x).im ≠ 0 := by
    intro h; apply him; simp only [lp, Complex.log_im] at h
    exact (Complex.arg_eq_zero_iff.1 h).2
  have hθπ : (lp x).im ≠ π := by
    intro h; apply him; simp only [lp, Complex.log_im] at h
    exact (Complex.arg_eq_pi_iff.1 h).2
  have hθ1 : -π < (lp x).im := by simp only [lp, Complex.log_im]; exact Complex.neg_pi_lt_arg _
  have hθ2 : (lp x).im ≤ π := by simp only [lp, Complex.log_im]; exact Complex.arg_le_pi _
  exact ⟨abs_pos.2 hθ0, abs_lt.2 ⟨hθ1, lt_of_le_of_ne hθ2 hθπ⟩⟩

section Congr
variable {F G : Flat} (h : ∀ x ∈ Ω, x.2 ≠ 0 → AgreeAt F G (lp x).re (lp x).im)
include h

lemma curlFull_ae : curlFnFull F =ᵐ[dx] curlFnFull G := by
  filter_upwards [ae_restrict_mem VK.isOpen_Ω.measurableSet, ae_restrict_of_ae ae_ne_axis]
    with x hx hx2
  obtain ⟨h0, -, -⟩ := h x hx hx2
  simp only [curlFnFull, h0]

lemma velFull_ae : velFnFull F =ᵐ[dx] velFnFull G := by
  filter_upwards [ae_restrict_mem VK.isOpen_Ω.measurableSet, ae_restrict_of_ae ae_ne_axis]
    with x hx hx2
  obtain ⟨-, h1, h2⟩ := h x hx hx2
  simp only [velFnFull, h1, h2]

end Congr

/-! ## 2. The stress triple at general κ -/

/-- `(e^{ξ} H, κ^{-1/2}(H_ξ − Q_θ), κ^{-1/2}(H_θ + Q_ξ))` at `ξ + iθ`. -/
def hqPk (κ : ℝ) (H Q : ℂ → ℂ) : Flat :=
  ![fun ξ θ => ((Real.exp ξ : ℝ) : ℂ) * H (pt ξ θ),
    fun ξ θ => ((Real.sqrt κ : ℝ) : ℂ)⁻¹ * (auxDξ H ξ θ - auxDθ Q ξ θ),
    fun ξ θ => ((Real.sqrt κ : ℝ) : ℂ)⁻¹ * (auxDθ H ξ θ + auxDξ Q ξ θ)]

/-- At κ = `rotKappa 1`, `hqPk` is HQOrth's `hqP progField`. -/
lemma hqPk_rot (H Q : ℂ → ℂ) : hqPk (rotKappa 1) H Q = hqP progField H Q := by
  funext s ξ θ
  fin_cases s <;> simp [hqPk, hqP, progField, sk]

/-! ## 3. The pointwise identities on the full strip (no parity) -/

section PointFull
variable {H Q GH GQ : ℂ → ℂ}
  (hHper : ∀ w, H (w + 2 * π * Complex.I) = H w)
  (hQper : ∀ w, Q (w + 2 * π * Complex.I) = Q w)
  (hGH : ∀ z : ℂ, 1 ≤ ‖z‖ → GH z = H (Complex.log z))
  (hGQ : ∀ z : ℂ, 1 ≤ ‖z‖ → GQ z = Q (Complex.log z))

include hGH in
/-- The curl representative: `curlFnFull x = −c h(x)` on Ω. -/
lemma hqk_curl_full (κ : ℝ) {x : Point} (hx : x ∈ Ω) :
    curlFnFull (hqPk κ H Q) x = -c2 * GH (toC x) := by
  obtain ⟨-, -, h3⟩ := lp_facts hx
  have hz0 : toC x ≠ 0 := by intro h; rw [h, norm_zero] at h3; linarith
  have hn : (0 : ℝ) < ‖toC x‖ := norm_pos_iff.2 hz0
  have hH : H (pt (lp x).re (lp x).im) = H (Complex.log (toC x)) := by rw [lp, pt_log]
  have hexp : Real.exp (lp x).re = ‖toC x‖ := by
    rw [lp, Complex.log_re, Real.exp_log hn]
  simp only [curlFnFull, hqPk, Matrix.cons_val_zero, hexp, hH, hGH _ h3]
  have : ((‖toC x‖⁻¹ : ℝ) : ℂ) * (‖toC x‖ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hn.ne', Complex.ofReal_one]
  linear_combination (-c2 * H (Complex.log (toC x))) * this

include hHper hQper hGH hGQ in
/-- The velocity representative at a point of Ω where both extensions are differentiable:
`velFnFull x = (c/√κ) (∂₁h + ∂₀q, −∂₀h + ∂₁q)`. -/
lemma hqk_vel_full (κ : ℝ) {x : Point} (hx : x ∈ Ω) (dH : DifferentiableAt ℝ GH (toC x))
    (dQ : DifferentiableAt ℝ GQ (toC x)) :
    velFnFull (hqPk κ H Q) x = WithLp.toLp 2 ![
      c2 / ((Real.sqrt κ : ℝ) : ℂ) * (fderiv ℝ GH (toC x) Complex.I + fderiv ℝ GQ (toC x) 1),
      c2 / ((Real.sqrt κ : ℝ) : ℂ) * (-fderiv ℝ GH (toC x) 1 + fderiv ℝ GQ (toC x) Complex.I)] := by
  set z := toC x with hzdef
  have hr : 1 < ‖z‖ := by rw [hzdef, norm_toC]; exact hx
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hr; linarith
  have eHξ : auxDξ H (Complex.log z).re (Complex.log z).im = fderiv ℝ GH z z :=
    deriv_ξ hHper hGH hr dH
  have eHθ : auxDθ H (Complex.log z).re (Complex.log z).im = fderiv ℝ GH z (Complex.I * z) :=
    deriv_θ hHper hGH hr dH
  have eQξ : auxDξ Q (Complex.log z).re (Complex.log z).im = fderiv ℝ GQ z z :=
    deriv_ξ hQper hGQ hr dQ
  have eQθ : auxDθ Q (Complex.log z).re (Complex.log z).im = fderiv ℝ GQ z (Complex.I * z) :=
    deriv_θ hQper hGQ hr dQ
  rw [fderiv_decomp (fderiv ℝ GH z) z] at eHξ
  rw [fderiv_decomp (fderiv ℝ GH z) (Complex.I * z)] at eHθ
  rw [fderiv_decomp (fderiv ℝ GQ z) z] at eQξ
  rw [fderiv_decomp (fderiv ℝ GQ z) (Complex.I * z)] at eQθ
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add] at eHθ eQθ
  have hN : ((z.re * z.re + z.im * z.im : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    have := Complex.normSq_pos.2 hz0
    rw [Complex.normSq_apply] at this
    exact this.ne'
  have hlp : lp x = Complex.log z := rfl
  ext k
  fin_cases k
  · simp only [velFnFull, hqPk, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, PiLp.toLp_apply, Fin.zero_eta, Fin.isValue]
    generalize ((Real.sqrt κ : ℝ) : ℂ) = s
    rw [hlp, ← hzdef, eHξ, eHθ, eQξ, eQθ, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    push_cast
    push_cast at hN
    have hinv : ((z.re : ℂ) * z.re + z.im * z.im) * ((z.re : ℂ) * z.re + z.im * z.im)⁻¹ = 1 :=
      mul_inv_cancel₀ hN
    linear_combination (c2 * s⁻¹ * (fderiv ℝ GH z Complex.I + fderiv ℝ GQ z 1)) * hinv
  · simp only [velFnFull, hqPk, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, PiLp.toLp_apply, Fin.mk_one, Fin.isValue]
    generalize ((Real.sqrt κ : ℝ) : ℂ) = s
    rw [hlp, ← hzdef, eHξ, eHθ, eQξ, eQθ, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    push_cast
    push_cast at hN
    have hinv : ((z.re : ℂ) * z.re + z.im * z.im) * ((z.re : ℂ) * z.re + z.im * z.im)⁻¹ = 1 :=
      mul_inv_cancel₀ hN
    linear_combination (c2 * s⁻¹ * (-fderiv ℝ GH z 1 + fderiv ℝ GQ z Complex.I)) * hinv

end PointFull

/-! ## 4. The full-strip orthogonality -/

lemma curlMap_toVκ_ae_k (κ : ℝ) [Fact (0 < κ)] (w : VK.TestSol κ) :
    (VK.curlMap κ (VK.toVκ κ w) : Point → ℂ) =ᵐ[dx] fun x => VK.curlAt w.val x := by
  simp only [VK.curlMap, ContinuousLinearMap.comp_apply, VK.γ_toVκ, VK.γ₀_apply]
  filter_upwards [VK.curlL.coeFn_compLpL (VK.γ₀ₗ κ w), VK.coeFn_γ₀ₗ κ w] with x h1 h3
  rw [h1, h3, VK.curlL_gvec]

/-- **The H/Q orthogonality on the full strip**, for every κ > 0 and every trial field: `H`, `Q`
Lipschitz and `2πi`-periodic, no parity hypothesis. -/
theorem hq_test_full (κ : ℝ) [Fact (0 < κ)] {H Q : ℂ → ℂ} {KH KQ : ℝ≥0}
    (hHl : LipschitzWith KH H) (hQl : LipschitzWith KQ Q)
    (hHper : ∀ w, H (w + 2 * π * Complex.I) = H w) (hQper : ∀ w, Q (w + 2 * π * Complex.I) = Q w)
    (hF : FL2Full (hqPk κ H Q)) (w : VK.TestSol κ) :
    inner ℂ (VK.em κ (VK.toVκ κ w)) (flatFeatureFull (hqPk κ H Q)) = 0 := by
  obtain ⟨GH, hGHl, hGHe⟩ := (HQ.lipOn_log hHl hHper).extend_finite_dimension
  obtain ⟨GQ, hGQl, hGQe⟩ := (HQ.lipOn_log hQl hQper).extend_finite_dimension
  have hGH : ∀ z : ℂ, 1 ≤ ‖z‖ → GH z = H (Complex.log z) := fun z hz => (hGHe hz).symm
  have hGQ : ∀ z : ℂ, 1 ≤ ‖z‖ → GQ z = Q (Complex.log z) := fun z hz => (hGQe hz).symm
  have hgH := hGHl.comp toC.lipschitz
  have hgQ := hGQl.comp toC.lipschitz
  have hu := w.lip
  have hs0 : ((Real.sqrt κ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Fact.out : 0 < κ)).ne'
  rw [flatFeatureFull_of hF, VK.em_apply, WithLp.prod_inner_apply]
  rw [VK.ι_toVκ, VK.ι₀_apply, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  have key : ∀ᵐ x ∂dx, (inner ℂ ((VK.curlMap κ (VK.toVκ κ w) : Point → ℂ) x)
      ((hF.1.toLp (curlFnFull (hqPk κ H Q)) : Point → ℂ) x) +
      inner ℂ ((((Real.sqrt κ : ℝ) : ℂ) • VK.ι₀ₗ κ w : VK.Mass) x)
        ((hF.2.toLp (velFnFull (hqPk κ H Q)) : VK.Mass) x)) =
      c2 * hqIntegrand w.val (GH ∘ toC) (GQ ∘ toC) x := by
    filter_upwards [curlMap_toVκ_ae_k κ w, MemLp.coeFn_toLp hF.1, MemLp.coeFn_toLp hF.2,
      Lp.coeFn_smul ((Real.sqrt κ : ℝ) : ℂ) (VK.ι₀ₗ κ w), VK.coeFn_ι₀ₗ κ w,
      ae_restrict_mem VK.isOpen_Ω.measurableSet,
      ae_restrict_of_ae hgH.ae_differentiableAt, ae_restrict_of_ae hgQ.ae_differentiableAt]
      with x h1 h2 h3 h4 h5 hxΩ hdH hdQ
    have dH := differentiableAt_of_comp hdH
    have dQ := differentiableAt_of_comp hdQ
    rw [h1, h2, h3, h4, Pi.smul_apply, h5, hqk_curl_full (Q := Q) hGH κ hxΩ,
      hqk_vel_full hHper hQper hGH hGQ κ hxΩ dH dQ, inner_smul_left,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [hqIntegrand, RCLike.inner_apply', VK.vec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply,
      partialD_comp_toC dH, partialD_comp_toC dQ, toC_axis0, toC_axis1]
    rw [Complex.conj_ofReal]
    generalize ((Real.sqrt κ : ℝ) : ℂ) = s at hs0 ⊢
    field_simp
  rw [integral_congr_ae key, integral_const_mul, integral_dx_hq hu, plane_zero hu hgH hgQ, mul_zero]

/-- **The full-strip orthogonality on V_κ** (density). -/
theorem hq_orth_full (κ : ℝ) [Fact (0 < κ)] {H Q : ℂ → ℂ} {KH KQ : ℝ≥0}
    (hHl : LipschitzWith KH H) (hQl : LipschitzWith KQ Q)
    (hHper : ∀ w, H (w + 2 * π * Complex.I) = H w) (hQper : ∀ w, Q (w + 2 * π * Complex.I) = Q w)
    (hF : FL2Full (hqPk κ H Q)) (x : VK.Vκ κ) :
    inner ℂ (VK.em κ x) (flatFeatureFull (hqPk κ H Q)) = 0 := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((VK.em κ).continuous.inner continuous_const) continuous_const
  | ih w => exact hq_test_full κ hHl hQl hHper hQper hF w

/-! ## 5. Even parity -/

/-- Off the axis, the even extension of `hqPk κ H Q` is `hqPk κ H Q̂`, `Q̂` the odd extension of `Q`. -/
lemma even_slots {H Q : ℂ → ℂ} (hHeven : ∀ w, H (conj w) = H w) (hQeven : ∀ w, Q (conj w) = Q w)
    (hQ0 : ∀ w : ℂ, Real.sin w.im = 0 → Q w = 0) (κ ξ : ℝ) {θ : ℝ} (h0 : 0 < |θ|) (hπ : |θ| < π) :
    AgreeAt (flatEvenExt (hqPk κ H Q)) (hqPk κ H (HQ.oddExt Q)) ξ θ := by
  have hQhodd : ∀ w, HQ.oddExt Q (conj w) = (-1 : ℂ) * HQ.oddExt Q w := fun w => by
    rw [HQ.oddExt_conj Q hQeven hQ0 w]; ring
  have hHev : ∀ w, H (conj w) = (1 : ℂ) * H w := fun w => by rw [hHeven, one_mul]
  have eH0 : H (pt ξ |θ|) = H (pt ξ θ) := by
    rcases lt_or_ge θ 0 with h | h
    · rw [abs_of_neg h, ← pt_conj, hHeven]
    · rw [abs_of_nonneg h]
  have eHξ : auxDξ H ξ |θ| = auxDξ H ξ θ := by
    rw [auxDξ_abs 1 hHev, ite_self, one_mul]; rfl
  have eHθ : auxDθ H ξ |θ| = sgnR θ * auxDθ H ξ θ := by
    rw [auxDθ_abs 1 hHev]; rfl
  have eQθ : auxDθ Q ξ |θ| = auxDθ (HQ.oddExt Q) ξ θ := by
    rw [auxDθ_oddExt Q ξ h0 hπ, auxDθ_abs (-1) hQhodd,
      show (if θ < 0 then -(-1 : ℂ) else 1) = 1 by split_ifs <;> norm_num, one_mul]; rfl
  have eQξ : auxDξ Q ξ |θ| = sgnR θ * auxDξ (HQ.oddExt Q) ξ θ := by
    rw [auxDξ_oddExt Q ξ h0 hπ, auxDξ_abs (-1) hQhodd]; rfl
  refine ⟨?_, ?_, ?_⟩
  · show ((Real.exp ξ : ℝ) : ℂ) * H (pt ξ |θ|) = ((Real.exp ξ : ℝ) : ℂ) * H (pt ξ θ)
    rw [eH0]
  · show ((Real.sqrt κ : ℝ) : ℂ)⁻¹ * (auxDξ H ξ |θ| - auxDθ Q ξ |θ|) =
      ((Real.sqrt κ : ℝ) : ℂ)⁻¹ * (auxDξ H ξ θ - auxDθ (HQ.oddExt Q) ξ θ)
    rw [eHξ, eQθ]
  · show sgnR θ * (((Real.sqrt κ : ℝ) : ℂ)⁻¹ * (auxDθ H ξ |θ| + auxDξ Q ξ |θ|)) =
      ((Real.sqrt κ : ℝ) : ℂ)⁻¹ * (auxDθ H ξ θ + auxDξ (HQ.oddExt Q) ξ θ)
    rw [eHθ, eQξ]
    linear_combination (((Real.sqrt κ : ℝ) : ℂ)⁻¹ *
      (auxDθ H ξ θ + auxDξ (HQ.oddExt Q) ξ θ)) * sgnR_mul_self θ

/-- **The H/Q orthogonality at every κ > 0, even parity, on a trial field**: the statement of `hq_test`
with `VK.em κ` and `hqPk κ`. -/
theorem hq_test_k (κ : ℝ) [Fact (0 < κ)] {H Q : ℂ → ℂ} {KH KQ : ℝ≥0}
    (hHl : LipschitzWith KH H) (hQl : LipschitzWith KQ Q)
    (hHper : ∀ w, H (w + 2 * π * Complex.I) = H w) (hHeven : ∀ w, H (conj w) = H w)
    (hQper : ∀ w, Q (w + 2 * π * Complex.I) = Q w) (hQeven : ∀ w, Q (conj w) = Q w)
    (hQ0 : ∀ w : ℂ, Real.sin w.im = 0 → Q w = 0) (hF : FL2 (hqPk κ H Q))
    (w : VK.TestSol κ) :
    inner ℂ (VK.em κ (VK.toVκ κ w)) (flatFeature (hqPk κ H Q)) = 0 := by
  have hslot : ∀ x ∈ Ω, x.2 ≠ 0 →
      AgreeAt (flatEvenExt (hqPk κ H Q)) (hqPk κ H (HQ.oddExt Q)) (lp x).re (lp x).im :=
    fun x _ hx2 => even_slots hHeven hQeven hQ0 κ _ (lp_im_bounds hx2).1 (lp_im_bounds hx2).2
  have e1 := curlFull_ae hslot
  have e2 := velFull_ae hslot
  have hE := (fl2_iff_full _).1 hF
  have hF' : FL2Full (hqPk κ H (HQ.oddExt Q)) := ⟨hE.1.ae_eq e1, hE.2.ae_eq e2⟩
  rw [flatFeature_eq_full, flatFeatureFull_congr e1 e2]
  exact hq_test_full κ hHl (HQ.lip_oddExt hQl hQ0) hHper (HQ.oddExt_periodic Q hQper) hF' w

/-- **The H/Q orthogonality at every κ > 0, even parity, on V_κ.** -/
theorem hq_orth_k (κ : ℝ) [Fact (0 < κ)] {H Q : ℂ → ℂ} {KH KQ : ℝ≥0}
    (hHl : LipschitzWith KH H) (hQl : LipschitzWith KQ Q)
    (hHper : ∀ w, H (w + 2 * π * Complex.I) = H w) (hHeven : ∀ w, H (conj w) = H w)
    (hQper : ∀ w, Q (w + 2 * π * Complex.I) = Q w) (hQeven : ∀ w, Q (conj w) = Q w)
    (hQ0 : ∀ w : ℂ, Real.sin w.im = 0 → Q w = 0) (hF : FL2 (hqPk κ H Q))
    (x : VK.Vκ κ) :
    inner ℂ (VK.em κ x) (flatFeature (hqPk κ H Q)) = 0 := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((VK.em κ).continuous.inner continuous_const) continuous_const
  | ih w => exact hq_test_k κ hHl hQl hHper hHeven hQper hQeven hQ0 hF w

/-- At κ = `rotKappa 1`, `hq_test_k` is `hq_test` (consistency). -/
theorem hq_test_k_rot {H Q : ℂ → ℂ} {KH KQ : ℝ≥0} (hHl : LipschitzWith KH H)
    (hQl : LipschitzWith KQ Q)
    (hHper : ∀ w, H (w + 2 * π * Complex.I) = H w) (hHeven : ∀ w, H (conj w) = H w)
    (hQper : ∀ w, Q (w + 2 * π * Complex.I) = Q w) (hQeven : ∀ w, Q (conj w) = Q w)
    (hQ0 : ∀ w : ℂ, Real.sin w.im = 0 → Q w = 0) (hF : FL2 (hqP progField H Q))
    (w : VK.TestSol κ₁) :
    inner ℂ (VK.em κ₁ (VK.toVκ κ₁ w)) (flatFeature (hqP progField H Q)) = 0 := by
  rw [← hqPk_rot] at hF ⊢
  exact hq_test_k (rotKappa 1) hHl hQl hHper hHeven hQper hQeven hQ0 hF w

/-! ## 6. Odd parity -/

/-- Off the axis, the odd extension of `hqPk κ H Q` is `hqPk κ Ĥ Q`, `Ĥ` the odd extension of `H`. -/
lemma odd_slots {H Q : ℂ → ℂ} (hHeven : ∀ w, H (conj w) = H w)
    (hH0 : ∀ w : ℂ, Real.sin w.im = 0 → H w = 0) (hQeven : ∀ w, Q (conj w) = Q w)
    (κ ξ : ℝ) {θ : ℝ} (h0 : 0 < |θ|) (hπ : |θ| < π) :
    AgreeAt (flatOddExt (hqPk κ H Q)) (hqPk κ (HQ.oddExt H) Q) ξ θ := by
  have hHhodd : ∀ w, HQ.oddExt H (conj w) = (-1 : ℂ) * HQ.oddExt H w := fun w => by
    rw [HQ.oddExt_conj H hHeven hH0 w]; ring
  have hQev : ∀ w, Q (conj w) = (1 : ℂ) * Q w := fun w => by rw [hQeven, one_mul]
  have hpos : 0 ≤ Real.sin |θ| := (Real.sin_pos_of_pos_of_lt_pi h0 hπ).le
  have eH0 : sgnR θ * H (pt ξ |θ|) = HQ.oddExt H (pt ξ θ) := by
    unfold sgnR
    rcases lt_or_ge θ 0 with h | h
    · rw [if_pos h]
      have e : pt ξ θ = conj (pt ξ |θ|) := by rw [pt_conj, abs_of_neg h, neg_neg]
      rw [e, HQ.oddExt_conj H hHeven hH0, HQ.oddExt, pt_im', if_pos hpos]
      ring
    · have hs : 0 ≤ Real.sin θ := by rwa [abs_of_nonneg h] at hpos
      rw [if_neg (not_lt.2 h), one_mul, abs_of_nonneg h, HQ.oddExt, pt_im', if_pos hs]
  have eHξ : auxDξ H ξ |θ| = sgnR θ * auxDξ (HQ.oddExt H) ξ θ := by
    rw [auxDξ_oddExt H ξ h0 hπ, auxDξ_abs (-1) hHhodd]; rfl
  have eHθ : auxDθ H ξ |θ| = auxDθ (HQ.oddExt H) ξ θ := by
    rw [auxDθ_oddExt H ξ h0 hπ, auxDθ_abs (-1) hHhodd,
      show (if θ < 0 then -(-1 : ℂ) else 1) = 1 by split_ifs <;> norm_num, one_mul]; rfl
  have eQξ : auxDξ Q ξ |θ| = auxDξ Q ξ θ := by
    rw [auxDξ_abs 1 hQev, ite_self, one_mul]; rfl
  have eQθ : auxDθ Q ξ |θ| = sgnR θ * auxDθ Q ξ θ := by
    rw [auxDθ_abs 1 hQev]; rfl
  refine ⟨?_, ?_, ?_⟩
  · show sgnR θ * (((Real.exp ξ : ℝ) : ℂ) * H (pt ξ |θ|)) =
      ((Real.exp ξ : ℝ) : ℂ) * HQ.oddExt H (pt ξ θ)
    rw [← eH0]; ring
  · show sgnR θ * (((Real.sqrt κ : ℝ) : ℂ)⁻¹ * (auxDξ H ξ |θ| - auxDθ Q ξ |θ|)) =
      ((Real.sqrt κ : ℝ) : ℂ)⁻¹ * (auxDξ (HQ.oddExt H) ξ θ - auxDθ Q ξ θ)
    rw [eHξ, eQθ]
    linear_combination (((Real.sqrt κ : ℝ) : ℂ)⁻¹ *
      (auxDξ (HQ.oddExt H) ξ θ - auxDθ Q ξ θ)) * sgnR_mul_self θ
  · show ((Real.sqrt κ : ℝ) : ℂ)⁻¹ * (auxDθ H ξ |θ| + auxDξ Q ξ |θ|) =
      ((Real.sqrt κ : ℝ) : ℂ)⁻¹ * (auxDθ (HQ.oddExt H) ξ θ + auxDξ Q ξ θ)
    rw [eHθ, eQξ]

/-- **The H/Q orthogonality at every κ > 0, odd parity, on a trial field.** `H`, `Q` are the half-strip
fields given as even functions on ℂ (as in `hq_test`), with `H = 0` where `sin (Im w) = 0` (σ = 0 on the
axis); the feature is the odd-sector map `flatFeatureO` (F₀, F₁ odd, F₂ even). -/
theorem hq_test_odd_k (κ : ℝ) [Fact (0 < κ)] {H Q : ℂ → ℂ} {KH KQ : ℝ≥0}
    (hHl : LipschitzWith KH H) (hQl : LipschitzWith KQ Q)
    (hHper : ∀ w, H (w + 2 * π * Complex.I) = H w) (hHeven : ∀ w, H (conj w) = H w)
    (hH0 : ∀ w : ℂ, Real.sin w.im = 0 → H w = 0)
    (hQper : ∀ w, Q (w + 2 * π * Complex.I) = Q w) (hQeven : ∀ w, Q (conj w) = Q w)
    (hF : FL2Full (flatOddExt (hqPk κ H Q))) (w : VK.TestSol κ) :
    inner ℂ (VK.em κ (VK.toVκ κ w)) (flatFeatureO (hqPk κ H Q)) = 0 := by
  have hslot : ∀ x ∈ Ω, x.2 ≠ 0 →
      AgreeAt (flatOddExt (hqPk κ H Q)) (hqPk κ (HQ.oddExt H) Q) (lp x).re (lp x).im :=
    fun x _ hx2 => odd_slots hHeven hH0 hQeven κ _ (lp_im_bounds hx2).1 (lp_im_bounds hx2).2
  have e1 := curlFull_ae hslot
  have e2 := velFull_ae hslot
  have hF' : FL2Full (hqPk κ (HQ.oddExt H) Q) := ⟨hF.1.ae_eq e1, hF.2.ae_eq e2⟩
  rw [flatFeatureO, flatFeatureFull_congr e1 e2]
  exact hq_test_full κ (HQ.lip_oddExt hHl hH0) hQl (HQ.oddExt_periodic H hHper) hQper hF' w

/-- **The H/Q orthogonality at every κ > 0, odd parity, on V_κ.** -/
theorem hq_orth_odd_k (κ : ℝ) [Fact (0 < κ)] {H Q : ℂ → ℂ} {KH KQ : ℝ≥0}
    (hHl : LipschitzWith KH H) (hQl : LipschitzWith KQ Q)
    (hHper : ∀ w, H (w + 2 * π * Complex.I) = H w) (hHeven : ∀ w, H (conj w) = H w)
    (hH0 : ∀ w : ℂ, Real.sin w.im = 0 → H w = 0)
    (hQper : ∀ w, Q (w + 2 * π * Complex.I) = Q w) (hQeven : ∀ w, Q (conj w) = Q w)
    (hF : FL2Full (flatOddExt (hqPk κ H Q))) (x : VK.Vκ κ) :
    inner ℂ (VK.em κ x) (flatFeatureO (hqPk κ H Q)) = 0 := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((VK.em κ).continuous.inner continuous_const) continuous_const
  | ih w => exact hq_test_odd_k κ hHl hQl hHper hHeven hH0 hQper hQeven hF w

end Stress
end Karman.Wake

#print axioms Karman.Wake.Stress.flatFeature_eq_full
#print axioms Karman.Wake.Stress.hq_test_full
#print axioms Karman.Wake.Stress.hq_orth_full
#print axioms Karman.Wake.Stress.hq_test_k
#print axioms Karman.Wake.Stress.hq_orth_k
#print axioms Karman.Wake.Stress.hq_test_k_rot
#print axioms Karman.Wake.Stress.hq_test_odd_k
#print axioms Karman.Wake.Stress.hq_orth_odd_k
