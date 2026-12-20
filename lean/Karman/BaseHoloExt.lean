import Karman.BaseHoloProof

/-! # Toward `BaseHolo`: the exterior part of the complex base stream (Round 8)

`notes/lean/base-complex-done.md`, Round 8. Continues `BaseHoloProof` (the `TameH` calculus).

* Coefficients. On a disc |z − l| < R with 0 < R < l the closed disc lies in Re z > 0, so `sqrtC` is holomorphic and
  z, √z ≠ 0 there. Every coefficient c(z) that is holomorphic on the closed disc is bounded on it (compactness), hence
  `TameH (ball l R) 0` (`TameH.coeff_closedBall`). This covers `fluxC`, `slopeC` (entire), `amplitudeC` and
  −fluxC/(2z). The lower bound ‖z √z‖² = ‖z‖³ ≥ (l − R)³ is recorded (`sq_norm_mul_sqrtC_ge`) but not needed.
* The leaf erfC(√2 y), y = √z θ/(2t): `tameH_erfC_sqrt2_leaf` (Re (√2 w)² = 2 Re w²).
* `tameH_elementary`: (z, q) ↦ `elementaryC z ξ θ (e^{−ξ/2})` is `TameH (ball l R) (1/2)`, mirroring
  `elementary_tame`; `tameH_harmonic`, `tameH_packet` (order 1); `tameH_exterior`, `tameH_matched` (order 1).
* From the strip to the plane (namespace `Karman.Wake`): off the circle r = 1, the axis x₂ = 0 and the z-free seam
  preimages (null), C(z)(x) = ±D_q p_z(Φ x)(Φ′ e) with Φ the chart (log r, polar angle) of the half plane of x and
  ‖Φ′ e‖ ≤ 1/r; inside the disc C(z) = −e₁. Hence **`baseHolo`**: `∃ M, BaseHolo l R M` for 0 < R < l, and
  **`contDiffAt_baseTransport_pos`**: `ContDiffAt ℝ 1 baseTransport l` for every l > 0, with no hypothesis.
-/

noncomputable section
namespace Karman.BaseC
open Real Karman.Wake.Base Karman.Wake.BaseBound Metric

/-! ## Small additions to the calculus -/

namespace TameH
variable {U : Set ℂ}

lemma const (c : ℂ) : TameH U 0 (fun _ _ => c) :=
  coeff (c := fun _ => c) (M := ‖c‖) (differentiableOn_const c) fun _ _ => le_rfl

lemma const_mul {a : ℝ} {F : ℂ → ℝ × ℝ → ℂ} (c : ℂ) (hF : TameH U a F) :
    TameH U a (fun z q => c * F z q) :=
  of_eq (zero_add a) ((const (U := U) c).mul hF)

lemma cmul {a : ℝ} {c : ℂ → ℂ} {F : ℂ → ℝ × ℝ → ℂ} (hc : TameH U 0 (fun z _ => c z))
    (hF : TameH U a F) : TameH U a (fun z q => c z * F z q) :=
  of_eq (zero_add a) (hc.mul hF)

lemma sub {a : ℝ} {F G : ℂ → ℝ × ℝ → ℂ} (hF : TameH U a F) (hG : TameH U a G) :
    TameH U a (fun z q => F z q - G z q) :=
  (hF.add (hG.const_mul (-1))).congr fun z q => by ring

/-- 1 − F, for F of order a ≥ 0. -/
lemma one_sub {a : ℝ} {F : ℂ → ℝ × ℝ → ℂ} (ha : 0 ≤ a) (hF : TameH U a F) :
    TameH U a (fun z q => 1 - F z q) :=
  ((const (U := U) 1).mono ha).sub hF

end TameH

/-! ## The disc and the coefficients -/

lemma re_pos_of_mem_closedBall {l R : ℝ} {z : ℂ} (hz : z ∈ closedBall (l : ℂ) R) :
    l - R ≤ z.re := by
  have h : ‖z - (l : ℂ)‖ ≤ R := by rw [← dist_eq_norm]; exact hz
  have h1 : |(z - (l : ℂ)).re| ≤ ‖z - (l : ℂ)‖ := Complex.abs_re_le_norm _
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  linarith [(abs_le.1 (h1.trans h)).1]

lemma sqrtC_ne_zero {z : ℂ} (hz : z ≠ 0) : sqrtC z ≠ 0 := fun h => by
  have := sqrtC_sq z
  rw [h, zero_pow two_ne_zero] at this
  exact hz this.symm

lemma differentiableAt_sqrtC {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ sqrtC z :=
  (differentiableOn_sqrtC z hz).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)

/-- A coefficient holomorphic on the closed disc is bounded on it, hence `TameH` of order 0 on the open disc. -/
lemma TameH.coeff_closedBall {l R : ℝ} {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c (closedBall (l : ℂ) R)) :
    TameH (ball (l : ℂ) R) 0 (fun z _ => c z) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (l : ℂ) R).exists_bound_of_continuousOn hc.continuousOn
  exact TameH.coeff (hc.mono ball_subset_closedBall) fun z hz => hM z (ball_subset_closedBall hz)

lemma differentiable_fluxC : Differentiable ℂ fluxC := by
  unfold fluxC seriesC; fun_prop

lemma differentiable_slopeC : Differentiable ℂ slopeC := by
  unfold slopeC exteriorSeriesC; fun_prop

lemma differentiableAt_amplitudeC {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ amplitudeC z := by
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl _ hz
  have hden : 4 * (π : ℂ) * z * sqrtC z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (Complex.ofReal_ne_zero.2 pi_ne_zero)) hz0)
      (sqrtC_ne_zero hz0)
  have hd : DifferentiableAt ℂ (fun z => 4 * (π : ℂ) * z * sqrtC z) z :=
    ((differentiableAt_const _).mul differentiableAt_id).mul (differentiableAt_sqrtC hz)
  exact ((differentiable_fluxC z).pow 2).div hd hden

lemma differentiableAt_w0coeff {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun z => -fluxC z / (2 * z)) z :=
  (differentiable_fluxC z).neg.div ((differentiableAt_const _).mul differentiableAt_id)
    (mul_ne_zero two_ne_zero hz)

/-- The coefficients of the exterior part on the disc |z − l| < R, 0 < R < l. -/
theorem tameH_coeffs {l R : ℝ} (hRl : R < l) :
    TameH (ball (l : ℂ) R) 0 (fun z _ => fluxC z) ∧ TameH (ball (l : ℂ) R) 0 (fun z _ => slopeC z) ∧
      TameH (ball (l : ℂ) R) 0 (fun z _ => amplitudeC z) ∧
      TameH (ball (l : ℂ) R) 0 (fun z _ => -fluxC z / (2 * z)) := by
  have hre : ∀ z ∈ closedBall (l : ℂ) R, 0 < z.re := fun z hz => by
    linarith [re_pos_of_mem_closedBall hz]
  refine ⟨TameH.coeff_closedBall differentiable_fluxC.differentiableOn,
    TameH.coeff_closedBall differentiable_slopeC.differentiableOn,
    TameH.coeff_closedBall fun z hz => (differentiableAt_amplitudeC (hre z hz)).differentiableWithinAt,
    TameH.coeff_closedBall fun z hz => (differentiableAt_w0coeff fun h => ?_).differentiableWithinAt⟩
  have := hre z hz
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- ‖z √z‖² = ‖z‖³, so ‖z √z‖² ≥ (l − R)³ on the closed disc (recorded; the compactness bound is what is used). -/
lemma sq_norm_mul_sqrtC_ge {l R : ℝ} (hRl : R < l) {z : ℂ} (hz : z ∈ closedBall (l : ℂ) R) :
    (l - R) ^ 3 ≤ ‖z * sqrtC z‖ ^ 2 := by
  have hn : ‖sqrtC z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, sqrtC_sq]
  have h1 : l - R ≤ ‖z‖ := (re_pos_of_mem_closedBall hz).trans (Complex.re_le_norm z)
  have h0 : 0 ≤ l - R := by linarith
  rw [norm_mul, mul_pow, hn]
  calc (l - R) ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ h0 h1 3
    _ = ‖z‖ ^ 2 * ‖z‖ := by ring

/-! ## The leaf erfC(√2 y) -/

lemma hasDerivAt_erfC_sqrt2 (w : ℂ) :
    HasDerivAt (fun w => erfC (((√2 : ℝ) : ℂ) * w))
      (((2 / √π : ℝ) : ℂ) * Complex.exp (-((((√2 : ℝ) : ℂ) * w) ^ 2)) * ((√2 : ℝ) : ℂ)) w := by
  have h1 : HasDerivAt (fun w : ℂ => ((√2 : ℝ) : ℂ) * w) ((√2 : ℝ) : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (((√2 : ℝ) : ℂ))
  exact (hasDerivAt_erfC _).comp w h1

/-- y ↦ erfC(√2 y) on the sqrt sector: order 1/2 on the disc, y = √z θ/(2t). -/
theorem tameH_erfC_sqrt2_leaf {l R : ℝ} (hR : 0 < R) (hRl : R < l) :
    TameH (ball (l : ℂ) R) (1 / 2)
      (fun z q => erfC (((√2 : ℝ) : ℂ) * (sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ)))) := by
  set a₀ : ℝ := (l - R) / (l + R)
  have ha₀ : 0 < a₀ := div_pos (by linarith) (by linarith)
  have h2 : ‖((√2 : ℝ) : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have h2' : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine tameH_sqrt_leaf hR hRl (H := fun w => erfC (((√2 : ℝ) : ℂ) * w)) (MH := 1 / √a₀)
    (MH' := 2 / √π * √2) (fun w => (hasDerivAt_erfC_sqrt2 w).differentiableAt) fun w hw => ?_
  have hsec : a₀ * ‖((√2 : ℝ) : ℂ) * w‖ ^ 2 ≤ ((((√2 : ℝ) : ℂ) * w) ^ 2).re := by
    have e : ((2 : ℂ) * w ^ 2).re = 2 * (w ^ 2).re := by simp
    rw [norm_mul, mul_pow, h2, mul_pow, h2', e]
    linarith
  refine ⟨norm_erfC_le_of_re _ ha₀ hsec, ?_⟩
  rw [(hasDerivAt_erfC_sqrt2 w).deriv, ← deriv_erfC, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_mul_of_nonneg_right (norm_deriv_erfC_le (le_trans (by positivity) hsec))
    (Real.sqrt_nonneg 2)

/-! ## The elementary profile -/

/-- The variable of the exterior profiles, y = √z θ/(2t), t = e^{−ξ/2}, with the real factor kept real. -/
def yC (z : ℂ) (q : ℝ × ℝ) : ℂ := sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ)

lemma elementaryC_eq (z : ℂ) (ξ θ t : ℝ) :
    elementaryC z ξ θ t = elementaryCore z ξ θ t (sqrtC z * ((θ / (2 * t) : ℝ) : ℂ)) := by
  unfold elementaryC
  congr 1
  push_cast
  ring

/-- `elementaryCore` written out, y kept abstract. -/
lemma elementaryCore_expand (z : ℂ) (ξ θ t : ℝ) (y : ℂ) :
    elementaryCore z ξ θ t y =
      ((1 - rise (π / 4) (π / 2) θ : ℝ) : ℂ) *
        (-fluxC z / (2 * z) * (1 - erfC y) +
          (t : ℂ) * (amplitudeC z * (((√(π / 2) : ℝ) : ℂ) * (1 - erfC (((√2 : ℝ) : ℂ) * y)) +
            ((√π : ℝ) : ℂ) / 2 * (Complex.exp (-(y ^ 2)) * erfC y))) +
          (t : ℂ) * (t : ℂ) * (ξ : ℂ) * (slopeC z * (y * Complex.exp (-(y ^ 2))))) := by
  simp only [elementaryCore, erfcC]
  ring

/-- **The elementary profile is `TameH` of order 1/2** on |z − l| < R, 0 < R < l (`elementary_tame` at complex λ). -/
theorem tameH_elementary {l R : ℝ} (hR : 0 < R) (hRl : R < l) :
    TameH (ball (l : ℂ) R) (1 / 2) (fun z q => elementaryC z q.1 q.2 (exp (-q.1 / 2))) := by
  obtain ⟨_, hS, hA, h0⟩ := tameH_coeffs (l := l) (R := R) hRl
  have E := tameH_erfC_leaf hR hRl
  have E2 := tameH_erfC_sqrt2_leaf hR hRl
  have G := tameH_gauss_leaf hR hRl
  have X := tameH_xgauss_leaf hR hRl
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have T := TameH.ofTame (U := ball (l : ℂ) R) tame_t
  have Xi := TameH.ofTame (U := ball (l : ℂ) R) Tame.fst
  have hc : Tame 0 (fun q : ℝ × ℝ => 1 - rise (π / 4) (π / 2) q.2) :=
    (Tame.const (1 : ℝ)).sub (Tame.pw_snd (pw_rise _ _))
  have Cut := TameH.ofTame (U := ball (l : ℂ) R) hc
  have P0 := h0.cmul (E.one_sub hh)
  have P1 := hA.cmul ((((E2.one_sub hh).const_mul (((√(π / 2) : ℝ) : ℂ))).mono (by norm_num : (1 / 2 : ℝ) ≤ 1)).add
    (TameH.of_eq (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) (G.mul E) |>.const_mul (((√π : ℝ) : ℂ) / 2)))
  have A1 := TameH.of_eq (by norm_num : (-1 / 2 : ℝ) + 1 = 1 / 2) (T.mul P1)
  have A2 := TameH.of_eq (by norm_num : (-1 / 2 : ℝ) + -1 / 2 + 1 + 1 / 2 = 1 / 2)
    (((T.mul T).mul Xi).mul (hS.cmul X))
  have hsum := (TameH.of_eq (zero_add _) (Cut.mul ((P0.add A1).add A2)))
  refine hsum.congr fun z q => ?_
  rw [elementaryC_eq, elementaryCore_expand]

/-! ## The harmonic part -/

open private phase from Karman.BaseExterior

/-- A z-free complex `Tame` function. -/
lemma TameH.ofTameC {U : Set ℂ} {a : ℝ} {f : ℝ × ℝ → ℂ} (hf : Tame a f) : TameH U a (fun _ q => f q) := by
  obtain ⟨K, L, C, hC, h⟩ := hf
  exact ⟨K, L, C, hC, fun q hq h1 h2 =>
    ⟨differentiableOn_const _, fun v => differentiableOn_const _, fun z _ => h q hq h1 h2⟩⟩

/-- An `if P then 0 else F` with P independent of z and q. -/
lemma TameH.ite_zero {U : Set ℂ} {a : ℝ} {F : ℂ → ℝ × ℝ → ℂ} (P : Prop) [Decidable P]
    (h : ¬P → TameH U a F) : TameH U a (fun z q => if P then 0 else F z q) := by
  by_cases hP : P
  · exact (TameH.zero a).congr fun z q => by simp [hP]
  · exact (h hP).congr fun z q => by simp [hP]

lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := fun h => by
  rw [h, Complex.zero_re] at hz; exact lt_irrefl _ hz

lemma differentiable_potentialC (j m : ℕ) : Differentiable ℂ (fun z => potentialC z j m) := by
  unfold potentialC exteriorSeriesC; fun_prop

/-- **The harmonic part is `TameH` of order 1** on |z − l| < R, R < l (`harmonic_tame` at complex λ). -/
theorem tameH_harmonic {l R : ℝ} (hRl : R < l) :
    TameH (ball (l : ℂ) R) 1 (fun z q => harmonicC z q.1 q.2 (exp (-q.1 / 2))) := by
  have hre : ∀ z ∈ closedBall (l : ℂ) R, 0 < z.re := fun z hz => by
    linarith [re_pos_of_mem_closedBall hz]
  have c0 : TameH (ball (l : ℂ) R) 0 (fun z _ => fluxC z / (2 * z)) :=
    TameH.coeff_closedBall fun z hz => ((differentiable_fluxC z).div
      ((differentiableAt_const _).mul differentiableAt_id)
      (mul_ne_zero two_ne_zero (ne_zero_of_re_pos (hre z hz)))).differentiableWithinAt
  have c1 : TameH (ball (l : ℂ) R) 0 (fun z _ => -amplitudeC z * ((√(π / 2) : ℝ) : ℂ)) :=
    TameH.coeff_closedBall fun z hz =>
      ((differentiableAt_amplitudeC (hre z hz)).neg.mul_const _).differentiableWithinAt
  have H0 := c0.cmul (TameH.ofTame (U := ball (l : ℂ) R)
    ((Tame.const (1 : ℝ)).sub (Tame.snd.div_const π)))
  have H1 := TameH.of_eq (by norm_num : (-1 / 2 : ℝ) + 0 = -1 / 2)
    ((TameH.ofTame (U := ball (l : ℂ) R) tame_t).mul
      (c1.cmul (TameH.ofTame (U := ball (l : ℂ) R) (Tame.comp_snd (good_cos 2)))))
  have hz : Tame 1 (fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ) + Complex.I * ((q.2 - π : ℝ) : ℂ)) :=
    Tame.fst.ofReal.add (((Tame.snd.sub (Tame.const π)).ofReal.const_mul Complex.I).mono zero_le_one)
  have H2 : TameH (ball (l : ℂ) R) 1 (fun z q => ∑ j ∈ Finset.Ico (2 : ℕ) 7,
      ((exp (-q.1 / 2) : ℝ) : ℂ) ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
        potentialC z j m * (((Complex.exp (-Complex.I * (j : ℂ) * ((q.2 : ℝ) : ℂ) / 2) * phase j *
          (((q.1 : ℝ) : ℂ) + Complex.I * ((q.2 - π : ℝ) : ℂ)) ^ m).re : ℝ) : ℂ)) := by
    refine TameH.sum _ fun j _ => ?_
    have hrot : Tame 0 (fun q : ℝ × ℝ => Complex.exp (-Complex.I * (j : ℂ) * ((q.2 : ℝ) : ℂ) / 2)) :=
      (Tame.cexp_snd (-Complex.I * (j : ℂ) / 2) (by simp)).congr fun q _ => by ring_nf
    have hin : TameH (ball (l : ℂ) R) ((j : ℝ) / 2) (fun z q => ∑ m ∈ Finset.range (j / 2 + 1),
        potentialC z j m * (((Complex.exp (-Complex.I * (j : ℂ) * ((q.2 : ℝ) : ℂ) / 2) * phase j *
          (((q.1 : ℝ) : ℂ) + Complex.I * ((q.2 - π : ℝ) : ℂ)) ^ m).re : ℝ) : ℂ)) := by
      refine TameH.sum _ fun m hm => ?_
      have hm' : (m : ℝ) ≤ j / 2 := by
        rw [Finset.mem_range] at hm
        have : 2 * m ≤ j := by omega
        have : ((2 * m : ℕ) : ℝ) ≤ j := by exact_mod_cast this
        push_cast at this; linarith
      exact (TameH.coeff_closedBall (differentiable_potentialC j m).differentiableOn).cmul
        (TameH.ofTame (((((hrot.mul (Tame.const (phase j))).mul (hz.pow m)).re)).mono (by linarith)))
    exact TameH.mono (by linarith) ((TameH.ofTameC (tame_t.ofReal.pow j)).mul hin)
  refine (((H0.mono zero_le_one).add (H1.mono (by norm_num))).add H2).congr fun z q => ?_
  simp only [harmonicC]
  ring

/-! ## The polynomial packet -/

open private b from Karman.BaseExterior

/-- (1 − rise 7 9 v)·A(v), A C¹: `Good1` (the proof of `good_packet` with A generic). -/
lemma good_cut79 {A : ℝ → ℝ} (hA : ContDiff ℝ 1 A) : Good1 (fun v => (1 - rise 7 9 v) * A v) := by
  have hAd : Differentiable ℝ A := hA.differentiable one_ne_zero
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 9)).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 9)).exists_bound_of_continuousOn
    (hA.continuous_deriv le_rfl).continuousOn
  have hM : 0 ≤ max (max M1 M2) 0 := le_max_right _ _
  refine ⟨92 * max (max M1 M2) 0, by positivity, fun v hv => ?_⟩
  obtain ⟨dR, DR, hR9⟩ := rise79 v
  have hd : HasDerivAt (fun v => (1 - rise 7 9 v) * A v)
      ((0 - deriv (rise 7 9) v) * A v + (1 - rise 7 9 v) * deriv A v) v :=
    ((hasDerivAt_const v 1).sub dR.hasDerivAt).mul (hAd v).hasDerivAt
  have b1 : |1 - rise 7 9 v| ≤ 32 := (abs_sub _ _).trans (by
    rw [abs_one]; linarith [abs_rise_le 7 9 v])
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · show |(1 - rise 7 9 v) * A v| ≤ _
    by_cases h9 : v ≤ 9
    · have a1 := hM1 v ⟨hv, h9⟩
      rw [Real.norm_eq_abs] at a1
      have a1' : |A v| ≤ max (max M1 M2) 0 := a1.trans ((le_max_left _ _).trans (le_max_left _ _))
      rw [abs_mul]
      have := mul_le_mul b1 a1' (abs_nonneg _) (by norm_num)
      linarith
    · rw [(hR9 (not_le.1 h9).le).1, sub_self, zero_mul, abs_zero]; positivity
  · rw [hd.deriv]
    by_cases h9 : v ≤ 9
    · have a1 := hM1 v ⟨hv, h9⟩
      have a2 := hM2 v ⟨hv, h9⟩
      rw [Real.norm_eq_abs] at a1 a2
      have a1' : |A v| ≤ max (max M1 M2) 0 := a1.trans ((le_max_left _ _).trans (le_max_left _ _))
      have a2' : |deriv A v| ≤ max (max M1 M2) 0 :=
        a2.trans ((le_max_right _ _).trans (le_max_left _ _))
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, zero_sub, abs_neg]
      have u1 := mul_le_mul DR a1' (abs_nonneg _) (by norm_num)
      have u2 := mul_le_mul b1 a2' (abs_nonneg _) (by norm_num)
      linarith
    · obtain ⟨e1, e2⟩ := hR9 (not_le.1 h9).le
      rw [e1, e2]; simp only [sub_self, zero_mul, add_zero, abs_zero]; positivity

/-- The profile coefficients, 0 for j > 6. -/
def pcC (z : ℂ) (j k n : ℕ) : ℂ := if j ≤ 6 then profileCoeffC z j k n else 0

lemma rawC_eq (z : ℂ) (j k : ℕ) (w : ℕ → ℝ) :
    rawC z j k w = ∑ n ∈ Finset.range 95, pcC z j k n * (w n : ℂ) := by
  unfold rawC pcC
  split_ifs <;> simp

/-- The z-only coefficients of the Gaussian corrections of `adjustedC`. -/
def c0C (z : ℂ) (j k : ℕ) : ℂ :=
  -axisC z j k - ∑ n ∈ Finset.range 95, pcC z j k n * (((-1 : ℝ) ^ n : ℝ) : ℂ)

def c2C (z : ℂ) (j k : ℕ) : ℂ :=
  axisSecondC z (j - 2) k / (b : ℂ) ^ 2 -
    ∑ n ∈ Finset.range 95, pcC z j k n * (((-1 : ℝ) ^ n * 4 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 243 : ℝ) : ℂ)

/-- The z-free profiles of the packet, cut off at v = 9. -/
def gT (n : ℕ) (v : ℝ) : ℝ :=
  (1 - rise 7 9 v) * (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (2 * v / 9 - 1)
def gA (v : ℝ) : ℝ := (1 - rise 7 9 v) * ((1 + v ^ 2) * exp (-(v ^ 2)))
def gB (v : ℝ) : ℝ := (1 - rise 7 9 v) * (v ^ 2 / 2 * exp (-(v ^ 2)))

lemma packet_alg (r : ℂ) (pc w : ℕ → ℂ) (A : ℂ) :
    r * (∑ n ∈ Finset.range 95, pc n * w n + A) = ∑ n ∈ Finset.range 95, pc n * (r * w n) + r * A := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

/-- (1 − rise 7 9 v)·adjustedC z v j k as a combination of z-only coefficients and z-free profiles. -/
lemma cut_adjustedC_eq (z : ℂ) (v : ℝ) (j k : ℕ) :
    ((1 - rise 7 9 v : ℝ) : ℂ) * adjustedC z v j k =
      ∑ n ∈ Finset.range 95, pcC z j k n * ((gT n v : ℝ) : ℂ) + c0C z j k * ((gA v : ℝ) : ℂ) +
        c2C z j k * ((gB v : ℝ) : ℂ) := by
  simp only [adjustedC, rawC_eq, c0C, c2C, gT, gA, gB, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [packet_alg]
  ring

/-- `polynomialPacketC` with the cutoff moved inside the double sum. -/
lemma polynomialPacketC_eq (z : ℂ) (ξ θ t : ℝ) :
    polynomialPacketC z ξ θ t = ∑ j ∈ Finset.Ico (2 : ℕ) 9,
      ∑ k ∈ Finset.range ((if j ≤ 6 then j / 2 else (j - 2) / 2) + 1),
        (t : ℂ) ^ j * (if j = 2 ∧ k = 1 then 0 else (ξ : ℂ) ^ k *
          (((1 - rise 7 9 (b * θ / t) : ℝ) : ℂ) * adjustedC z (b * θ / t) j k)) := by
  unfold polynomialPacketC
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

lemma contDiff_cheb (n : ℕ) :
    ContDiff ℝ 1 (fun v : ℝ => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (2 * v / 9 - 1)) :=
  (polyContDiff _).comp (by fun_prop)

lemma differentiableOn_axisC {l R : ℝ} (hRl : R < l) (j k : ℕ) :
    DifferentiableOn ℂ (fun z => axisC z j k) (closedBall (l : ℂ) R) := by
  intro z hz
  have hre : 0 < z.re := by linarith [re_pos_of_mem_closedBall hz]
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold axisC
  split_ifs
  · exact (differentiable_fluxC z).div ((differentiableAt_const _).mul differentiableAt_id)
      (mul_ne_zero two_ne_zero (ne_zero_of_re_pos hre))
  · exact differentiableAt_const _
  · exact (differentiableAt_amplitudeC hre).neg.mul_const _
  · exact differentiableAt_const _
  · exact DifferentiableAt.fun_sum fun m _ =>
      ((differentiable_potentialC j m z).mul_const _).mul_const _
  · exact differentiableAt_const _

lemma differentiable_pcC (j k n : ℕ) : Differentiable ℂ (fun z => pcC z j k n) := by
  unfold pcC
  split_ifs
  · unfold profileCoeffC exteriorSeriesC; fun_prop
  · fun_prop

lemma differentiableOn_c0C {l R : ℝ} (hRl : R < l) (j k : ℕ) :
    DifferentiableOn ℂ (fun z => c0C z j k) (closedBall (l : ℂ) R) := by
  unfold c0C
  exact (differentiableOn_axisC hRl j k).neg.sub
    (DifferentiableOn.fun_sum fun n _ => ((differentiable_pcC j k n).mul_const _).differentiableOn)

lemma differentiableOn_c2C {l R : ℝ} (hRl : R < l) (j k : ℕ) :
    DifferentiableOn ℂ (fun z => c2C z j k) (closedBall (l : ℂ) R) := by
  unfold c2C axisSecondC
  refine DifferentiableOn.sub ?_
    (DifferentiableOn.fun_sum fun n _ => ((differentiable_pcC j k n).mul_const _).differentiableOn)
  refine DifferentiableOn.div_const ?_ _
  exact (((differentiableOn_axisC hRl _ _).const_mul _).sub
    ((differentiableOn_axisC hRl _ _).const_mul _)).add ((differentiableOn_axisC hRl _ _).const_mul _)

lemma good_gT (n : ℕ) : Good1 (gT n) := good_cut79 (contDiff_cheb n)

lemma good_gA : Good1 gA := good_cut79 (A := fun v => (1 + v ^ 2) * exp (-(v ^ 2))) (by fun_prop)

lemma good_gB : Good1 gB := good_cut79 (A := fun v => v ^ 2 / 2 * exp (-(v ^ 2))) (by fun_prop)

/-- v = bθ/t composed with a `Good1` profile, lifted z-free. -/
lemma tameH_v_comp {U : Set ℂ} {G : ℝ → ℝ} (hG : Good1 G) :
    TameH U (1 / 2) (fun _ q => ((G (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ)) :=
  TameH.ofTame (Tame.comp hG (by norm_num) tame_v tame_v_nonneg)

/-- One (j, k) term of the packet, cutoff included. -/
lemma tameH_packet_term {l R : ℝ} (hRl : R < l) (j k : ℕ) :
    TameH (ball (l : ℂ) R) (1 / 2) (fun z q =>
      ∑ n ∈ Finset.range 95, pcC z j k n * ((gT n (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ) +
        c0C z j k * ((gA (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ) +
        c2C z j k * ((gB (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ)) := by
  have hs : TameH (ball (l : ℂ) R) (1 / 2) (fun z q =>
      ∑ n ∈ Finset.range 95, pcC z j k n * ((gT n (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ)) :=
    TameH.sum _ fun n _ => TameH.cmul (c := fun z => pcC z j k n)
      (TameH.coeff_closedBall (differentiable_pcC j k n).differentiableOn) (tameH_v_comp (good_gT n))
  have h0 : TameH (ball (l : ℂ) R) (1 / 2) (fun z q =>
      c0C z j k * ((gA (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ)) :=
    TameH.cmul (c := fun z => c0C z j k) (TameH.coeff_closedBall (differentiableOn_c0C hRl j k))
      (tameH_v_comp good_gA)
  have h2 : TameH (ball (l : ℂ) R) (1 / 2) (fun z q =>
      c2C z j k * ((gB (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ)) :=
    TameH.cmul (c := fun z => c2C z j k) (TameH.coeff_closedBall (differentiableOn_c2C hRl j k))
      (tameH_v_comp good_gB)
  exact (hs.add h0).add h2

/-- The packet in the expanded form of `polynomialPacketC_eq` and `cut_adjustedC_eq`. -/
lemma tameH_packet_sum {l R : ℝ} (hRl : R < l) :
    TameH (ball (l : ℂ) R) 1 (fun z q => ∑ j ∈ Finset.Ico (2 : ℕ) 9,
      ∑ k ∈ Finset.range ((if j ≤ 6 then j / 2 else (j - 2) / 2) + 1),
        ((exp (-q.1 / 2) : ℝ) : ℂ) ^ j * (if j = 2 ∧ k = 1 then 0 else ((q.1 : ℝ) : ℂ) ^ k *
          (∑ n ∈ Finset.range 95, pcC z j k n * ((gT n (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ) +
            c0C z j k * ((gA (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ) +
            c2C z j k * ((gB (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ)))) := by
  refine TameH.sum _ fun j _ => TameH.sum _ fun k hk => ?_
  have hk' : 2 * k ≤ j := by
    rw [Finset.mem_range] at hk
    split_ifs at hk <;> omega
  have hkr : (k : ℝ) ≤ j / 2 := by
    have : ((2 * k : ℕ) : ℝ) ≤ j := by exact_mod_cast hk'
    push_cast at this; linarith
  have ht : TameH (ball (l : ℂ) R) ((j : ℝ) * (-1 / 2)) (fun _ q => ((exp (-q.1 / 2) : ℝ) : ℂ) ^ j) :=
    TameH.ofTameC (tame_t.ofReal.pow j)
  have hx : TameH (ball (l : ℂ) R) ((k : ℝ) * 1) (fun _ q => ((q.1 : ℝ) : ℂ) ^ k) :=
    TameH.ofTameC (Tame.fst.ofReal.pow k)
  have hi := TameH.ite_zero (U := ball (l : ℂ) R) (j = 2 ∧ k = 1) fun _ => hx.mul (tameH_packet_term hRl j k)
  exact TameH.mono (by linarith) (ht.mul hi)

/-- **The polynomial packet is `TameH` of order 1** on |z − l| < R, R < l (`packet_tame` at complex λ). -/
theorem tameH_packet {l R : ℝ} (hRl : R < l) :
    TameH (ball (l : ℂ) R) 1 (fun z q => polynomialPacketC z q.1 q.2 (exp (-q.1 / 2))) := by
  refine (tameH_packet_sum hRl).congr fun z q => ?_
  rw [polynomialPacketC_eq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [cut_adjustedC_eq]

/-! ## The exterior and matched streams -/

/-- **The complex exterior stream is `TameH` of order 1** on |z − l| < R, 0 < R < l. -/
theorem tameH_exterior {l R : ℝ} (hR : 0 < R) (hRl : R < l) :
    TameH (ball (l : ℂ) R) 1 (fun z q => exteriorC z q.1 q.2) :=
  (((tameH_harmonic hRl).add ((tameH_elementary hR hRl).mono (by norm_num))).add
    (tameH_packet hRl)).congr fun z q => rfl

/-- **The complex matched stream is `TameH` of order 1** on |z − l| < R, 0 < R < l: off finitely many z-free
lines of the strip, z ↦ p_z(q) and z ↦ D_q p_z(q) v are holomorphic on the disc and ‖p_z(q)‖, ‖D_q p_z(q)‖ ≤ C e^ξ
(the complex `matched_tame`). -/
theorem tameH_matched {l R : ℝ} (hR : 0 < R) (hRl : R < l) :
    TameH (ball (l : ℂ) R) 1 (fun z q => matchedC z q.1 q.2) := by
  have hχ : Tame 0 (fun q : ℝ × ℝ => rise (bx 167) (bx 174) q.1) := Tame.pw_fst (pw_rise _ _)
  have h1 := TameH.of_eq (zero_add 1)
    ((TameH.ofTame (U := ball (l : ℂ) R) ((Tame.const (1 : ℝ)).sub hχ)).mul (tameH_interior l R))
  have h2 := TameH.of_eq (zero_add 1) ((TameH.ofTame (U := ball (l : ℂ) R) hχ).mul (tameH_exterior hR hRl))
  exact (h1.add h2).congr fun z q => rfl

end Karman.BaseC

/-! ## From the strip to the plane: `BaseHolo` -/

namespace Karman.Wake
open Real Filter Set MeasureTheory Metric Karman.Wake.BaseBound Karman.BaseC
open scoped Topology

/-- Near a point where the complex stream is y₂ + s·p_z(Φ y), C(z)(x) is read off D p_z(Φ x) ∘ Φ′. -/
lemma baseFlowC_of_local {z : ℂ} {x : Point} {Φ : Point → ℝ × ℝ} {Φ' : Point →L[ℝ] ℝ × ℝ} (s : ℂ)
    (hΦ : HasFDerivAt Φ Φ' x)
    (hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (Φ x))
    (hloc : baseStreamC z =ᶠ[𝓝 x] fun y => ((y.2 : ℝ) : ℂ) + s * matchedC z (Φ y).1 (Φ y).2) :
    Base.baseFlowC z x 0 = s * fderiv ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (Φ x) (Φ' (0, 1)) ∧
      Base.baseFlowC z x 1 =
        -(s * fderiv ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (Φ x) (Φ' (1, 0))) := by
  have h2 : HasFDerivAt (fun y : Point => ((y.2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hasFDerivAt_snd
  have hP := (hd.hasFDerivAt.comp x hΦ).const_mul s
  have hf : HasFDerivAt (baseStreamC z) (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
      s • (fderiv ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (Φ x)).comp Φ') x :=
    (h2.add hP).congr_of_eventuallyEq hloc
  refine ⟨?_, ?_⟩
  · simp only [Base.baseFlowC]
    rw [hf.fderiv]
    simp
  · simp only [Base.baseFlowC, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    rw [hf.fderiv]
    simp

/-- The disc: C(z) = −e₁. -/
lemma baseFlowC_disc (z : ℂ) {x : Point} (hx : radius x < 1) :
    Base.baseFlowC z x 0 = -1 ∧ Base.baseFlowC z x 1 = 0 := by
  have e : baseStreamC z =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    unfold baseStreamC
    dsimp only
    exact if_pos (show √(y.1 ^ 2 + y.2 ^ 2) ≤ 1 from hy.le)
  have hf : fderiv ℝ (baseStreamC z) x = 0 := by rw [e.fderiv_eq]; simp
  simp [Base.baseFlowC, hf]

lemma norm_equivRealProd_le (w : ℂ) : ‖Complex.equivRealProdCLM w‖ ≤ ‖w‖ := by
  rw [Complex.equivRealProdCLM_apply]
  exact norm_prod_le_iff.2 ⟨by simpa using Complex.abs_re_le_norm w,
    by simpa using Complex.abs_im_le_norm w⟩

/-- The two charts (ξ, θ) = (log r, polar angle) of the upper and lower half planes and their derivatives. -/
def chartU (y : Point) : ℝ × ℝ := Complex.equivRealProdCLM (Complex.log (Complex.equivRealProdCLM.symm y))
def chartL (y : Point) : ℝ × ℝ :=
  Complex.equivRealProdCLM (Complex.conjCLE (Complex.log (Complex.equivRealProdCLM.symm y)))

def chartD (x : Point) : Point →L[ℝ] ℝ × ℝ := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
  (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.equivRealProdCLM.symm x)⁻¹).restrictScalars ℝ).comp
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ))
def chartDL (x : Point) : Point →L[ℝ] ℝ × ℝ := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
  (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.equivRealProdCLM.symm x)⁻¹).restrictScalars ℝ).comp
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)))

lemma norm_symm_eq_radius (y : Point) : ‖Complex.equivRealProdCLM.symm y‖ = radius y := by
  rw [Complex.equivRealProdCLM_symm_apply, Complex.norm_add_mul_I]; rfl

lemma hasFDerivAt_log_symm {x : Point} (hy : x.2 ≠ 0) :
    HasFDerivAt (fun y : Point => Complex.log (Complex.equivRealProdCLM.symm y))
      (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.equivRealProdCLM.symm x)⁻¹).restrictScalars ℝ).comp
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) x := by
  have hslit : Complex.equivRealProdCLM.symm x ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hy))
  have hlog := (Complex.hasStrictDerivAt_log hslit).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  exact HasFDerivAt.comp (g := Complex.log) x hlog (Complex.equivRealProdCLM.symm.hasFDerivAt (x := x))

lemma hasFDerivAt_chartU {x : Point} (hy : x.2 ≠ 0) : HasFDerivAt chartU (chartD x) x :=
  (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp x (hasFDerivAt_log_symm hy)

lemma hasFDerivAt_chartL {x : Point} (hy : x.2 ≠ 0) : HasFDerivAt chartL (chartDL x) x :=
  (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp x
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (hasFDerivAt_log_symm hy))

lemma chartU_eq {y : Point} (hy : 0 < y.2) : chartU y = (Real.log (radius y), polarAngle y) := by
  have hwim : (Complex.equivRealProdCLM.symm y).im = y.2 := by simp
  have hwre : (Complex.equivRealProdCLM.symm y).re = y.1 := by simp
  unfold chartU
  rw [Complex.equivRealProdCLM_apply, Complex.log_re, Complex.log_im, norm_symm_eq_radius,
    Complex.arg_of_im_pos (by rw [hwim]; exact hy), hwre, norm_symm_eq_radius]
  rfl

lemma chartL_eq {y : Point} (hy : y.2 < 0) : chartL y = (Real.log (radius y), polarAngle y) := by
  have hwim : (Complex.equivRealProdCLM.symm y).im = y.2 := by simp
  have hwre : (Complex.equivRealProdCLM.symm y).re = y.1 := by simp
  unfold chartL
  rw [Complex.equivRealProdCLM_apply, Complex.conjCLE_apply, Complex.conj_re, Complex.conj_im,
    Complex.log_re, Complex.log_im, norm_symm_eq_radius,
    Complex.arg_of_im_neg (by rw [hwim]; exact hy), hwre, norm_symm_eq_radius, neg_neg]
  rfl

lemma norm_chartD_le {x : Point} {e : Point} (he : ‖Complex.equivRealProdCLM.symm e‖ = 1) :
    ‖chartD x e‖ ≤ (radius x)⁻¹ := by
  change ‖Complex.equivRealProdCLM ((Complex.equivRealProdCLM.symm e) • (Complex.equivRealProdCLM.symm x)⁻¹)‖ ≤ _
  refine (norm_equivRealProd_le _).trans ?_
  rw [norm_smul, he, one_mul, norm_inv, norm_symm_eq_radius]

lemma norm_chartDL_le {x : Point} {e : Point} (he : ‖Complex.equivRealProdCLM.symm e‖ = 1) :
    ‖chartDL x e‖ ≤ (radius x)⁻¹ := by
  change ‖Complex.equivRealProdCLM (Complex.conjCLE
    ((Complex.equivRealProdCLM.symm e) • (Complex.equivRealProdCLM.symm x)⁻¹))‖ ≤ _
  refine (norm_equivRealProd_le _).trans ?_
  rw [Complex.conjCLE_apply, Complex.norm_conj, norm_smul, he, one_mul, norm_inv, norm_symm_eq_radius]

lemma e01_norm : ‖Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ))‖ = 1 := by
  rw [Complex.equivRealProdCLM_symm_apply]; simp
lemma e10_norm : ‖Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ))‖ = 1 := by
  rw [Complex.equivRealProdCLM_symm_apply]; simp

lemma strip_mem {x : Point} (hr : 1 < radius x) (hy : x.2 ≠ 0) :
    (Real.log (radius x), polarAngle x) ∈ strip := by
  have hu := abs_x1_lt_radius hy
  have hr0 : 0 < radius x := lt_trans one_pos hr
  refine ⟨Real.log_pos hr, ?_, ?_⟩
  · exact arccos_pos.2 ((div_lt_one hr0).2 hu.2)
  · exact arccos_lt_pi.2 (by rw [lt_div_iff₀ hr0]; linarith [hu.1])

/-- The z-free chart at x: the lower-half-plane chart if x₂ < 0, else the upper one; and the sign of p. -/
def chartS (x : Point) : Point → ℝ × ℝ := if x.2 < 0 then chartL else chartU
def chartDS (x : Point) : Point →L[ℝ] ℝ × ℝ := if x.2 < 0 then chartDL x else chartD x
def sgnS (x : Point) : ℂ := if x.2 < 0 then -1 else 1

/-- The complex stream near a point off the axis outside the disc, in either half plane. -/
lemma baseStreamC_local (z : ℂ) {x : Point} (hr : 1 < radius x) (hy : x.2 ≠ 0) :
    ‖sgnS x‖ = 1 ∧ HasFDerivAt (chartS x) (chartDS x) x ∧
      chartS x x = (Real.log (radius x), polarAngle x) ∧
      ‖chartDS x (0, 1)‖ ≤ (radius x)⁻¹ ∧ ‖chartDS x (1, 0)‖ ≤ (radius x)⁻¹ ∧
      baseStreamC z =ᶠ[𝓝 x] fun y => ((y.2 : ℝ) : ℂ) + sgnS x * matchedC z (chartS x y).1 (chartS x y).2 := by
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · simp only [chartS, chartDS, sgnS, if_pos hneg]
    refine ⟨by simp, hasFDerivAt_chartL hy, chartL_eq hneg,
      norm_chartDL_le e01_norm, norm_chartDL_le e10_norm, ?_⟩
    filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds hr),
      continuous_snd.continuousAt.eventually (gt_mem_nhds hneg)] with y h1 h2
    rw [chartL_eq h2]
    have h1' : ¬ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ≤ 1 := not_le.2 h1
    unfold baseStreamC
    simp only [h1', if_false, h2, if_true, neg_one_mul]
    rfl
  · have hn : ¬ x.2 < 0 := not_lt.2 hpos.le
    simp only [chartS, chartDS, sgnS, if_neg hn]
    refine ⟨by simp, hasFDerivAt_chartU hy, chartU_eq hpos,
      norm_chartD_le e01_norm, norm_chartD_le e10_norm, ?_⟩
    filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds hr),
      continuous_snd.continuousAt.eventually (lt_mem_nhds hpos)] with y h1 h2
    rw [chartU_eq h2]
    have h1' : ¬ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ≤ 1 := not_le.2 h1
    unfold baseStreamC
    simp only [h1', if_false, not_lt.2 h2.le, one_mul]
    rfl

lemma bound_aux {A : ℝ × ℝ →L[ℝ] ℂ} {u : ℝ × ℝ} {s : ℂ} {C r : ℝ} (hr : 0 < r) (hs : ‖s‖ = 1)
    (hA : ‖A‖ ≤ C * exp (1 * Real.log r)) (hu : ‖u‖ ≤ r⁻¹) : ‖s * A u‖ ≤ C := by
  rw [one_mul, exp_log hr] at hA
  rw [norm_mul, hs, one_mul]
  calc ‖A u‖ ≤ ‖A‖ * ‖u‖ := A.le_opNorm u
    _ ≤ (C * r) * r⁻¹ := mul_le_mul hA hu (norm_nonneg _) (le_trans (norm_nonneg _) hA)
    _ = C := by field_simp

/-- **`BaseHolo` holds** on every disc |z − l| < R with 0 < R < l: for a.e. x and each k, z ↦ C(z)(x)_k is
holomorphic on the disc and bounded there by a constant independent of x and z. -/
theorem baseHolo {l R : ℝ} (hR : 0 < R) (hRl : R < l) : ∃ M, BaseHolo l R M := by
  obtain ⟨Kξ, Kθ, C, hC, h⟩ := tameH_matched hR hRl
  refine ⟨max 1 C, ?_⟩
  have a1 : ∀ᵐ x ∂(volume : Measure Point), x ∉ {x : Point | radius x = 1} :=
    measure_eq_zero_iff_ae_notMem.1 (volume_radius_eq 1)
  have a2 : ∀ᵐ x ∂(volume : Measure Point), x ∉ {x : Point | x.2 = 0} :=
    measure_eq_zero_iff_ae_notMem.1 volume_snd_eq_zero
  have a3 : ∀ᵐ x ∂(volume : Measure Point), ∀ c ∈ Kξ, x ∉ {x : Point | radius x = exp c} :=
    (eventually_all_finset Kξ).2 fun c _ => measure_eq_zero_iff_ae_notMem.1 (volume_radius_eq _)
  have a4 : ∀ᵐ x ∂(volume : Measure Point), ∀ c ∈ Kθ, x ∉ {x : Point | polarAngle x = c} :=
    (eventually_all_finset Kθ).2 fun c _ => measure_eq_zero_iff_ae_notMem.1 (volume_polarAngle_eq _)
  filter_upwards [a1, a2, a3, a4] with x h1 h2 h3 h4
  intro k
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have e0 : ∀ z, Base.baseFlowC z x 0 = -1 := fun z => (baseFlowC_disc z hlt).1
    have e1 : ∀ z, Base.baseFlowC z x 1 = 0 := fun z => (baseFlowC_disc z hlt).2
    fin_cases k
    · refine ⟨(differentiableOn_const (-1 : ℂ)).congr fun z _ => e0 z, fun z _ => ?_⟩
      show ‖Base.baseFlowC z x 0‖ ≤ _
      rw [e0 z]; simp
    · refine ⟨(differentiableOn_const (0 : ℂ)).congr fun z _ => e1 z, fun z _ => ?_⟩
      show ‖Base.baseFlowC z x 1‖ ≤ _
      rw [e1 z]; simp
  · have hr0 : 0 < radius x := lt_trans one_pos hgt
    have hξ : Real.log (radius x) ∉ Kξ := fun hm => h3 _ hm (by rw [exp_log hr0])
    have hθ : polarAngle x ∉ Kθ := fun hm => h4 _ hm rfl
    obtain ⟨-, g, bd⟩ := h _ (strip_mem hgt h2) hξ hθ
    obtain ⟨hs, -, -, hn01, hn10, -⟩ := baseStreamC_local 0 hgt h2
    have hform : ∀ z ∈ ball (l : ℂ) R,
        Base.baseFlowC z x 0 = sgnS x * fderiv ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2)
          (Real.log (radius x), polarAngle x) (chartDS x (0, 1)) ∧
        Base.baseFlowC z x 1 = -(sgnS x * fderiv ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2)
          (Real.log (radius x), polarAngle x) (chartDS x (1, 0))) := fun z hz => by
      obtain ⟨-, hΦ, hΦx, -, -, hloc⟩ := baseStreamC_local z hgt h2
      have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (chartS x x) := by
        rw [hΦx]; exact (bd z hz).1
      have := baseFlowC_of_local (sgnS x) hΦ hd hloc
      rwa [hΦx] at this
    fin_cases k
    · refine ⟨((g (chartDS x (0, 1))).const_mul (sgnS x)).congr fun z hz => (hform z hz).1,
        fun z hz => ?_⟩
      show ‖Base.baseFlowC z x 0‖ ≤ _
      rw [(hform z hz).1]
      exact (bound_aux hr0 hs (bd z hz).2.2 hn01).trans (le_max_right _ _)
    · refine ⟨((g (chartDS x (1, 0))).const_mul (sgnS x)).neg.congr fun z hz => (hform z hz).2,
        fun z hz => ?_⟩
      show ‖Base.baseFlowC z x 1‖ ≤ _
      rw [(hform z hz).2, norm_neg]
      exact (bound_aux hr0 hs (bd z hz).2.2 hn10).trans (le_max_right _ _)

/-- **The base transport block is C¹ in λ** at every l > 0, with no hypothesis: `contDiffAt_baseTransport` with
`baseHolo` on the disc of radius l/2. -/
theorem contDiffAt_baseTransport_pos {l : ℝ} (hl : 0 < l) : ContDiffAt ℝ 1 baseTransport l := by
  obtain ⟨M, hM⟩ := baseHolo (half_pos hl) (half_lt_self hl)
  exact contDiffAt_baseTransport (half_pos hl) (half_le_self hl.le) hM

end Karman.Wake

#print axioms Karman.BaseC.tameH_coeffs
#print axioms Karman.BaseC.sq_norm_mul_sqrtC_ge
#print axioms Karman.BaseC.tameH_erfC_sqrt2_leaf
#print axioms Karman.BaseC.tameH_elementary
#print axioms Karman.BaseC.tameH_harmonic
#print axioms Karman.BaseC.cut_adjustedC_eq
#print axioms Karman.BaseC.tameH_packet
#print axioms Karman.BaseC.tameH_exterior
#print axioms Karman.BaseC.tameH_matched
#print axioms Karman.Wake.baseHolo
#print axioms Karman.Wake.contDiffAt_baseTransport_pos
