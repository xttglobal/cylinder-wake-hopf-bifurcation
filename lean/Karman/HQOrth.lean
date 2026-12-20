import Karman.StressRepId
import Karman.HQOrthIBP

/-! # The H/Q orthogonality `HQOrth` holds for every archive

`StressRepId` left `HQOrth A` as a BLOCKED hypothesis: for every `u ∈ V_κ`,

  ⟪em u, flatFeature (e^{ξ} H, (H_ξ − Q_θ)/√κ, (H_θ + Q_ξ)/√κ)⟫ = 0.

Here it is proved (`hqOrth`). By `hqOrth_of_test` it suffices to take `u = toVκ w`, `w` a Lipschitz trial
field. Write `h = H ∘ log` and `q = Q̂ ∘ log`, `Q̂ = oddExt Q` the odd extension of `Q` (sign of `sin θ`), both
extended from `{|z| ≥ 1}` to Lipschitz functions on the plane (`HQ.lipOn_log`, McShane). Then, with
`c = 2^{-1/2}`, at almost every `x ∈ Ω` (`curl_pt`, `vel_pt`)

  curlFn x = −c h(x),   velFn x = (c/√κ) (∂₁h + ∂₀q, −∂₀h + ∂₁q),

so the pairing is `c ∫ [−conj(curl w) h + conj(w₀)(∂₁h + ∂₀q) + conj(w₁)(−∂₀h + ∂₁q)]`, which is a sum of
four integrals `∫ conj(∂ᵢw_k) g + conj(w_k) ∂ᵢg`, plus `∫ conj(div w) q = 0`; each vanishes by
integration by parts on the plane (`HQ.ibp_zero`). The chain rule through `exp` uses the `2πi`-periodicity of
`H` and `Q`; the fold `θ ↦ |θ|` uses that `H` is even and `Q̂` odd in `θ`.
-/

noncomputable section
namespace Karman.Wake
namespace Stress
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Real NNReal

/-! ## 1. Chain rule through `exp` -/

lemma pt_im' (ξ θ : ℝ) : (pt ξ θ).im = θ := by simp [pt]

lemma pt_conj (s t : ℝ) : conj (pt s t) = pt s (-t) := by
  apply Complex.ext <;> simp [pt]

lemma pt_log (z : ℂ) : pt (Complex.log z).re (Complex.log z).im = Complex.log z := by
  simp only [pt, Complex.re_add_im]

section Chain
variable {P G : ℂ → ℂ} (hper : ∀ w, P (w + 2 * π * Complex.I) = P w)
  (hG : ∀ z : ℂ, 1 ≤ ‖z‖ → G z = P (Complex.log z))
include hper hG

lemma G_exp {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : G (Complex.exp (pt s t)) = P (pt s t) := by
  rw [hG _ (by rw [Complex.norm_exp, pt_re]; exact Real.one_le_exp hs), HQ.per_log_exp hper]

lemma deriv_ξ {z : ℂ} (hz : 1 < ‖z‖) (hd : DifferentiableAt ℝ G z) :
    deriv (fun s : ℝ => P (pt s (Complex.log z).im)) (Complex.log z).re = fderiv ℝ G z z := by
  set ξ := (Complex.log z).re
  set θ := (Complex.log z).im
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hξ : 0 < ξ := by simp only [ξ, Complex.log_re]; exact Real.log_pos hz
  have hez : Complex.exp (pt ξ θ) = z := by rw [pt_log, Complex.exp_log hz0]
  have hp : HasDerivAt (fun s : ℝ => pt s θ) 1 ξ := by
    have := ((hasDerivAt_id ξ).ofReal_comp).add_const ((θ : ℂ) * Complex.I)
    simpa [pt] using this
  have hc := hp.cexp
  have hG' : HasFDerivAt G (fderiv ℝ G z) (Complex.exp (pt ξ θ)) := by
    rw [hez]; exact hd.hasFDerivAt
  have hcomp := hG'.comp_hasDerivAt ξ hc
  have e : (fun s : ℝ => P (pt s θ)) =ᶠ[𝓝 ξ] (G ∘ fun s => Complex.exp (pt s θ)) := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    exact (G_exp hper hG (le_of_lt hs) θ).symm
  rw [e.deriv_eq, hcomp.deriv, hez, mul_one]

lemma deriv_θ {z : ℂ} (hz : 1 < ‖z‖) (hd : DifferentiableAt ℝ G z) :
    deriv (fun t : ℝ => P (pt (Complex.log z).re t)) (Complex.log z).im =
      fderiv ℝ G z (Complex.I * z) := by
  set ξ := (Complex.log z).re
  set θ := (Complex.log z).im
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hξ : 0 < ξ := by simp only [ξ, Complex.log_re]; exact Real.log_pos hz
  have hez : Complex.exp (pt ξ θ) = z := by rw [pt_log, Complex.exp_log hz0]
  have hp : HasDerivAt (fun t : ℝ => pt ξ t) Complex.I θ := by
    have := (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).const_add (ξ : ℂ)
    simpa [pt] using this
  have hc := hp.cexp
  have hG' : HasFDerivAt G (fderiv ℝ G z) (Complex.exp (pt ξ θ)) := by
    rw [hez]; exact hd.hasFDerivAt
  have hcomp := hG'.comp_hasDerivAt θ hc
  have e : (fun t : ℝ => P (pt ξ t)) = (G ∘ fun t => Complex.exp (pt ξ t)) := by
    funext t
    exact (G_exp hper hG hξ.le t).symm
  rw [e, hcomp.deriv, hez, mul_comm]

end Chain

/-! ## 2. Folding `θ ↦ |θ|` -/

section Fold
variable {P : ℂ → ℂ} (ε : ℂ) (hpar : ∀ w, P (conj w) = ε * P w)
include hpar

lemma auxDξ_abs (ξ θ : ℝ) :
    auxDξ P ξ |θ| = (if θ < 0 then ε else 1) * deriv (fun s => P (pt s θ)) ξ := by
  unfold auxDξ
  by_cases h : θ < 0
  · rw [if_pos h, abs_of_neg h]
    have e : (fun s : ℝ => P (pt s (-θ))) = fun s => ε * P (pt s θ) := by
      funext s; rw [← pt_conj, hpar]
    rw [e, deriv_const_mul_field]
  · rw [if_neg h, abs_of_nonneg (not_lt.1 h), one_mul]

lemma auxDθ_abs (ξ θ : ℝ) :
    auxDθ P ξ |θ| = (if θ < 0 then -ε else 1) * deriv (fun t => P (pt ξ t)) θ := by
  unfold auxDθ
  by_cases h : θ < 0
  · rw [if_pos h, abs_of_neg h]
    have e : (fun t : ℝ => P (pt ξ t)) = fun t => ε * P (pt ξ (-t)) := by
      funext t; rw [← hpar, pt_conj, neg_neg]
    have h2 : deriv (fun t => P (pt ξ (-t))) (-θ) = -deriv (fun t => P (pt ξ t)) θ := by
      have := deriv_comp_neg (fun t => P (pt ξ t)) (-θ)
      simp only [neg_neg] at this
      exact this
    conv_lhs => rw [e]
    rw [deriv_const_mul_field, h2]
    ring
  · rw [if_neg h, abs_of_nonneg (not_lt.1 h), one_mul]

end Fold

/-! ## 3. `Q` and its odd extension have the same coordinate derivatives on `0 < θ < π` -/

lemma auxDξ_oddExt (Q : ℂ → ℂ) (ξ : ℝ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    auxDξ Q ξ θ = auxDξ (HQ.oddExt Q) ξ θ := by
  have hs : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi h0 hπ).le
  unfold auxDξ
  congr 1
  funext s
  simp only [HQ.oddExt, pt_im', if_pos hs]

lemma auxDθ_oddExt (Q : ℂ → ℂ) (ξ : ℝ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    auxDθ Q ξ θ = auxDθ (HQ.oddExt Q) ξ θ := by
  unfold auxDθ
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds h0 hπ] with t ht
  have hs : 0 ≤ Real.sin t := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le
  simp only [HQ.oddExt, pt_im', if_pos hs]

/-! ## 4. The pointwise representatives -/

lemma fderiv_decomp (L : ℂ →L[ℝ] ℂ) (v : ℂ) : L v = (v.re : ℂ) * L 1 + (v.im : ℂ) * L Complex.I := by
  have e : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

lemma partialD_comp_toC {G : ℂ → ℂ} {x : Point} (hd : DifferentiableAt ℝ G (toC x)) (i : Idx) :
    partialD i (G ∘ toC) x = fderiv ℝ G (toC x) (toC (axis i)) := by
  unfold partialD
  rw [fderiv_comp x hd toC.differentiableAt, toC.fderiv]
  rfl

lemma differentiableAt_of_comp {G : ℂ → ℂ} {x : Point} (hd : DifferentiableAt ℝ (G ∘ toC) x) :
    DifferentiableAt ℝ G (toC x) := by
  have h1 : DifferentiableAt ℝ (G ∘ toC) (toC.symm (toC x)) := by
    rwa [toC.symm_apply_apply]
  have h2 := h1.comp (toC x) toC.symm.differentiableAt
  have e : (G ∘ toC) ∘ toC.symm = G := by
    funext z; simp
  rwa [e] at h2

section Pointwise
variable {H Q GH GQ : ℂ → ℂ}
  (hHper : ∀ w, H (w + 2 * π * Complex.I) = H w) (hHeven : ∀ w, H (conj w) = H w)
  (hQper : ∀ w, Q (w + 2 * π * Complex.I) = Q w) (hQeven : ∀ w, Q (conj w) = Q w)
  (hQ0 : ∀ w : ℂ, Real.sin w.im = 0 → Q w = 0)
  (hGH : ∀ z : ℂ, 1 ≤ ‖z‖ → GH z = H (Complex.log z))
  (hGQ : ∀ z : ℂ, 1 ≤ ‖z‖ → GQ z = HQ.oddExt Q (Complex.log z))

include hHeven hGH in
/-- The curl representative: `curlFn x = −c h(x)` on Ω. -/
lemma hq_curl_pt {x : Point} (hx : x ∈ Ω) :
    curlFn (hqP progField H Q) x = -c2 * GH (toC x) := by
  obtain ⟨h1, -, h3⟩ := lp_facts hx
  have hz0 : toC x ≠ 0 := by intro h; rw [h, norm_zero] at h3; linarith
  have hn : (0 : ℝ) < ‖toC x‖ := norm_pos_iff.2 hz0
  have hH : H (pt (lp x).re |(lp x).im|) = H (Complex.log (toC x)) := by
    by_cases h : (lp x).im < 0
    · rw [abs_of_neg h, ← pt_conj, hHeven, lp, pt_log]
    · rw [abs_of_nonneg (not_lt.1 h), lp, pt_log]
  have hexp : Real.exp (lp x).re = ‖toC x‖ := by
    rw [lp, Complex.log_re, Real.exp_log hn]
  simp only [curlFn, atHalf, hqP, Matrix.cons_val_zero, progField, one_ne_zero, if_false, if_true,
    hexp, hH, hGH _ h3]
  have : ((‖toC x‖⁻¹ : ℝ) : ℂ) * (‖toC x‖ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hn.ne', Complex.ofReal_one]
  linear_combination (-c2 * H (Complex.log (toC x))) * this

include hHper hHeven hQper hQeven hQ0 hGH hGQ in
/-- The velocity representative at a point of Ω off the real axis where both extensions are
differentiable: `velFn x = (c/√κ) (∂₁h + ∂₀q, −∂₀h + ∂₁q)`. -/
lemma hq_vel_pt {x : Point} (hx : x ∈ Ω) (hx2 : x.2 ≠ 0) (dH : DifferentiableAt ℝ GH (toC x))
    (dQ : DifferentiableAt ℝ GQ (toC x)) :
    velFn (hqP progField H Q) x = WithLp.toLp 2 ![
      c2 / sk * (fderiv ℝ GH (toC x) Complex.I + fderiv ℝ GQ (toC x) 1),
      c2 / sk * (-fderiv ℝ GH (toC x) 1 + fderiv ℝ GQ (toC x) Complex.I)] := by
  set z := toC x with hzdef
  have hr : 1 < ‖z‖ := by rw [hzdef, norm_toC]; exact hx
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hr; linarith
  have him : z.im ≠ 0 := by rw [hzdef, toC_im]; exact hx2
  set ξ := (Complex.log z).re
  set θ := (Complex.log z).im
  have hθ0 : θ ≠ 0 := by
    intro h; apply him
    simp only [θ, Complex.log_im] at h
    exact (Complex.arg_eq_zero_iff.1 h).2
  have hθπ : θ ≠ π := by
    intro h; apply him
    simp only [θ, Complex.log_im] at h
    exact (Complex.arg_eq_pi_iff.1 h).2
  have hθ1 : -π < θ := by simp only [θ, Complex.log_im]; exact Complex.neg_pi_lt_arg z
  have hθ2 : θ ≤ π := by simp only [θ, Complex.log_im]; exact Complex.arg_le_pi z
  have ha0 : 0 < |θ| := abs_pos.2 hθ0
  have haπ : |θ| < π := by
    rw [abs_lt]; exact ⟨hθ1, lt_of_le_of_ne hθ2 hθπ⟩
  -- parities
  have hQhper := HQ.oddExt_periodic Q hQper
  have hQhodd : ∀ w, HQ.oddExt Q (conj w) = (-1 : ℂ) * HQ.oddExt Q w := fun w => by
    rw [HQ.oddExt_conj Q hQeven hQ0 w]; ring
  have hHev : ∀ w, H (conj w) = (1 : ℂ) * H w := fun w => by rw [hHeven, one_mul]
  -- the four coordinate derivatives at (ξ, |θ|)
  have eHξ : auxDξ H ξ |θ| = fderiv ℝ GH z z := by
    rw [auxDξ_abs 1 hHev, deriv_ξ hHper hGH hr dH]; split_ifs <;> ring
  have eHθ : auxDθ H ξ |θ| = (if θ < 0 then -1 else 1) * fderiv ℝ GH z (Complex.I * z) := by
    rw [auxDθ_abs 1 hHev, deriv_θ hHper hGH hr dH]
  have eQξ : auxDξ Q ξ |θ| = (if θ < 0 then -1 else 1) * fderiv ℝ GQ z z := by
    rw [auxDξ_oddExt Q ξ ha0 haπ, auxDξ_abs (-1) hQhodd, deriv_ξ hQhper hGQ hr dQ]
  have eQθ : auxDθ Q ξ |θ| = fderiv ℝ GQ z (Complex.I * z) := by
    rw [auxDθ_oddExt Q ξ ha0 haπ, auxDθ_abs (-1) hQhodd, deriv_θ hQhper hGQ hr dQ]
    split_ifs <;> ring
  have hsg : sgnIm (lp x) = if θ < 0 then -1 else 1 := rfl
  have hlp : lp x = Complex.log z := rfl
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
  have hsk := sk_ne_zero
  ext k
  fin_cases k
  · simp only [velFn, atHalf, hqP, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, PiLp.toLp_apply, Fin.zero_eta, Fin.isValue]
    rw [hsg, hlp, ← hzdef, eHξ, eHθ, eQξ, eQθ, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    push_cast
    push_cast at hN
    have hinv : ((z.re : ℂ) * z.re + z.im * z.im) * ((z.re : ℂ) * z.re + z.im * z.im)⁻¹ = 1 :=
      mul_inv_cancel₀ hN
    split_ifs <;>
      linear_combination (c2 * sk⁻¹ * (fderiv ℝ GH z Complex.I + fderiv ℝ GQ z 1)) * hinv
  · simp only [velFn, atHalf, hqP, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, PiLp.toLp_apply, Fin.mk_one, Fin.isValue]
    rw [hsg, hlp, ← hzdef, eHξ, eHθ, eQξ, eQθ, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    push_cast
    push_cast at hN
    have hinv : ((z.re : ℂ) * z.re + z.im * z.im) * ((z.re : ℂ) * z.re + z.im * z.im)⁻¹ = 1 :=
      mul_inv_cancel₀ hN
    split_ifs <;>
      linear_combination (c2 * sk⁻¹ * (-fderiv ℝ GH z 1 + fderiv ℝ GQ z Complex.I)) * hinv

end Pointwise

/-! ## 5. The plane identity and the passage from Ω to the plane -/

/-- The integrand of the pairing (without the factor `c`), for a field `u` and two functions `gH, gQ`. -/
def hqIntegrand (u : Field ℂ) (gH gQ : Point → ℂ) (x : Point) : ℂ :=
  -(conj (VK.curlAt u x) * gH x) + (conj (u x 0) * (partialD 1 gH x + partialD 0 gQ x) +
    conj (u x 1) * (-partialD 0 gH x + partialD 1 gQ x))

lemma ae_ne_circle : ∀ᵐ x ∂(volume : Measure Point), radius x ≠ 1 := by
  rw [ae_iff]; simpa using VK.volume_circle

lemma ae_div_zero {u : Field ℂ} (hu : VK.LipSol u) :
    ∀ᵐ x ∂(volume : Measure Point), partialD 0 u x 0 + partialD 1 u x 1 = 0 := by
  have h2 := hu.2.2.2
  rw [dx, ae_restrict_iff' VK.isOpen_Ω.measurableSet] at h2
  filter_upwards [ae_ne_circle, h2] with x hx1 hx2
  by_cases h : x ∈ Ω
  · exact hx2 h
  · have hlt : radius x < 1 := by
      simp only [Ω, mem_setOf_eq, not_lt] at h
      exact lt_of_le_of_ne h hx1
    simp [VK.partialD_eq_zero_of_lt hu hlt]

/-- **The plane identity**: `∫ hqIntegrand = 0` for a trial field and two Lipschitz functions. -/
theorem plane_zero {u : Field ℂ} (hu : VK.LipSol u) {gH gQ : Point → ℂ} {KH KQ : ℝ≥0}
    (hH : LipschitzWith KH gH) (hQ : LipschitzWith KQ gQ) : ∫ x, hqIntegrand u gH gQ x = 0 := by
  obtain ⟨K0, hK0⟩ := hu.comp_lip 0
  obtain ⟨K1, hK1⟩ := hu.comp_lip 1
  have c0 := hu.comp_cpt 0
  have c1 := hu.comp_cpt 1
  have I1 := HQ.integrable_ibp hK0 c0 hH 1
  have I2 := HQ.integrable_ibp hK1 c1 hH 0
  have I3 := HQ.integrable_ibp hK0 c0 hQ 0
  have I4 := HQ.integrable_ibp hK1 c1 hQ 1
  have Z1 := HQ.ibp_zero hK0 c0 hH 1
  have Z2 := HQ.ibp_zero hK1 c1 hH 0
  have Z3 := HQ.ibp_zero hK0 c0 hQ 0
  have Z4 := HQ.ibp_zero hK1 c1 hQ 1
  have e1 := integral_add ((I1.sub I2).add I3) I4
  have e2 := integral_add (I1.sub I2) I3
  have e3 := integral_sub I1 I2
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3
  have e : (fun x => hqIntegrand u gH gQ x) =ᵐ[volume] fun x =>
      (conj (partialD 1 (fun y => u y 0) x) * gH x + conj (u x 0) * partialD 1 gH x) -
        (conj (partialD 0 (fun y => u y 1) x) * gH x + conj (u x 1) * partialD 0 gH x) +
        (conj (partialD 0 (fun y => u y 0) x) * gQ x + conj (u x 0) * partialD 0 gQ x) +
        (conj (partialD 1 (fun y => u y 1) x) * gQ x + conj (u x 1) * partialD 1 gQ x) := by
    filter_upwards [hu.ae_diff, ae_div_zero hu] with x hd hdiv
    rw [VK.partialD_comp hd 1 0, VK.partialD_comp hd 0 1, VK.partialD_comp hd 0 0,
      VK.partialD_comp hd 1 1]
    have hc : conj (partialD 0 u x 0) + conj (partialD 1 u x 1) = 0 := by
      rw [← map_add, hdiv, map_zero]
    simp only [hqIntegrand, VK.curlAt, map_sub]
    linear_combination (-gQ x) * hc
  rw [integral_congr_ae e, e1, e2, e3, Z1, Z2, Z3, Z4]
  simp

/-- Off Ω the integrand vanishes a.e., so its integral over Ω is its integral over the plane. -/
lemma integral_dx_hq {u : Field ℂ} (hu : VK.LipSol u) (gH gQ : Point → ℂ) :
    ∫ x, hqIntegrand u gH gQ x ∂dx = ∫ x, hqIntegrand u gH gQ x := by
  rw [dx]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [ae_ne_circle] with x hx hxΩ
  have hlt : radius x < 1 := by
    simp only [Ω, mem_setOf_eq, not_lt] at hxΩ
    exact lt_of_le_of_ne hxΩ hx
  have h0 := hu.2.2.1 x hxΩ
  simp [hqIntegrand, VK.curlAt, VK.partialD_eq_zero_of_lt hu hlt, h0]

/-! ## 6. Assembly -/

lemma curlMap_toVκ_ae (w : VK.TestSol κ₁) :
    (VK.curlMap κ₁ (VK.toVκ κ₁ w) : Point → ℂ) =ᵐ[dx] fun x => VK.curlAt w.val x := by
  simp only [VK.curlMap, ContinuousLinearMap.comp_apply, VK.γ_toVκ, VK.γ₀_apply]
  filter_upwards [VK.curlL.coeFn_compLpL (VK.γ₀ₗ κ₁ w), VK.coeFn_γ₀ₗ κ₁ w] with x h1 h3
  rw [h1, h3, VK.curlL_gvec]

lemma ae_ne_axis : ∀ᵐ x ∂(volume : Measure Point), x.2 ≠ 0 := by
  have e : {x : Point | ¬ x.2 ≠ 0} = univ ×ˢ {0} := by ext x; simp
  rw [ae_iff, e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- **The H/Q orthogonality on a trial field**, for any `H`, `Q` Lipschitz, `2πi`-periodic and even, with
`Q = 0` where `sin (Im w) = 0`. -/
theorem hq_test {H Q : ℂ → ℂ} {KH KQ : ℝ≥0} (hHl : LipschitzWith KH H) (hQl : LipschitzWith KQ Q)
    (hHper : ∀ w, H (w + 2 * π * Complex.I) = H w) (hHeven : ∀ w, H (conj w) = H w)
    (hQper : ∀ w, Q (w + 2 * π * Complex.I) = Q w) (hQeven : ∀ w, Q (conj w) = Q w)
    (hQ0 : ∀ w : ℂ, Real.sin w.im = 0 → Q w = 0) (hF : FL2 (hqP progField H Q))
    (w : VK.TestSol κ₁) :
    inner ℂ (VK.em κ₁ (VK.toVκ κ₁ w)) (flatFeature (hqP progField H Q)) = 0 := by
  obtain ⟨GH, hGHl, hGHe⟩ := (HQ.lipOn_log hHl hHper).extend_finite_dimension
  obtain ⟨GQ, hGQl, hGQe⟩ :=
    (HQ.lipOn_log (HQ.lip_oddExt hQl hQ0) (HQ.oddExt_periodic Q hQper)).extend_finite_dimension
  have hGH : ∀ z : ℂ, 1 ≤ ‖z‖ → GH z = H (Complex.log z) := fun z hz => (hGHe hz).symm
  have hGQ : ∀ z : ℂ, 1 ≤ ‖z‖ → GQ z = HQ.oddExt Q (Complex.log z) := fun z hz => (hGQe hz).symm
  have hgH := hGHl.comp toC.lipschitz
  have hgQ := hGQl.comp toC.lipschitz
  have hu := w.lip
  rw [flatFeature_of hF, VK.em_apply, WithLp.prod_inner_apply]
  rw [VK.ι_toVκ, VK.ι₀_apply, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  have key : ∀ᵐ x ∂dx, (inner ℂ ((VK.curlMap κ₁ (VK.toVκ κ₁ w) : Point → ℂ) x)
      ((hF.1.toLp (curlFn (hqP progField H Q)) : Point → ℂ) x) +
      inner ℂ ((((Real.sqrt κ₁ : ℝ) : ℂ) • VK.ι₀ₗ κ₁ w : VK.Mass) x)
        ((hF.2.toLp (velFn (hqP progField H Q)) : VK.Mass) x)) =
      c2 * hqIntegrand w.val (GH ∘ toC) (GQ ∘ toC) x := by
    filter_upwards [curlMap_toVκ_ae w, MemLp.coeFn_toLp hF.1, MemLp.coeFn_toLp hF.2,
      Lp.coeFn_smul ((Real.sqrt κ₁ : ℝ) : ℂ) (VK.ι₀ₗ κ₁ w), VK.coeFn_ι₀ₗ κ₁ w,
      ae_restrict_mem VK.isOpen_Ω.measurableSet, ae_restrict_of_ae ae_ne_axis,
      ae_restrict_of_ae hgH.ae_differentiableAt, ae_restrict_of_ae hgQ.ae_differentiableAt]
      with x h1 h2 h3 h4 h5 hxΩ hx2 hdH hdQ
    have dH := differentiableAt_of_comp hdH
    have dQ := differentiableAt_of_comp hdQ
    rw [h1, h2, h3, h4, Pi.smul_apply, h5, hq_curl_pt hHeven hGH hxΩ,
      hq_vel_pt hHper hHeven hQper hQeven hQ0 hGH hGQ hxΩ hx2 dH dQ, inner_smul_left,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [hqIntegrand, RCLike.inner_apply', VK.vec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply,
      partialD_comp_toC dH, partialD_comp_toC dQ, toC_axis0, toC_axis1]
    rw [show ((Real.sqrt κ₁ : ℝ) : ℂ) = sk from rfl, conj_sk]
    field_simp [sk_ne_zero]
  rw [integral_congr_ae key, integral_const_mul, integral_dx_hq hu, plane_zero hu hgH hgQ, mul_zero]

/-! ## 7. The theorem -/

lemma rho_of_sin {y : ℝ} (h : Real.sin y = 0) :
    TrialAngular.rho y = 0 ∨ TrialAngular.rho y = π := by
  have hc : (Real.cos y - 1) * (Real.cos y + 1) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq y]
  rcases mul_eq_zero.1 hc with h1 | h1
  · left
    rw [TrialAngular.rho, show Real.cos y = 1 by linarith, Real.arccos_one]
  · right
    rw [TrialAngular.rho, show Real.cos y = -1 by linarith, Real.arccos_neg_one]

/-- **`HQOrth A` holds for every archive** (formerly a BLOCKED hypothesis of `StressRepId`). -/
theorem hqOrth (A : TrialData.TrialArchive) : HQOrth A := by
  refine hqOrth_of_test A fun k n w => ?_
  obtain ⟨KH, hKH⟩ := auxH_lipschitz (A.coeff k n)
  obtain ⟨KQ, hKQ⟩ := auxQ_lipschitz (A.coeff k n)
  exact hq_test hKH hKQ (auxH_periodic _) (auxH_even _)
    (auxQ_periodic _) (auxQ_even _)
    (fun v hv => auxQ_axis _ (rho_of_sin hv)) (goodF_hq A k n).fl2 w

end Stress
end Karman.Wake

#print axioms Karman.Wake.Stress.plane_zero
#print axioms Karman.Wake.Stress.hq_test
#print axioms Karman.Wake.Stress.hqOrth
