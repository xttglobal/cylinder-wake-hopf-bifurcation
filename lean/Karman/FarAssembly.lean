import Karman.FarPremises
import Karman.FarRest
import Karman.FarBeyond
import Karman.BaseKnotFacts

/-!
# The base-change premise from its certified parts

`BaseChangeCertified` (`CentreSplit.lean`) as a theorem of the four certified-computation premises
`MeshChangeCertified`, `JoinSplineCertified` (`FarPremises`), `ChartRestCertified` (`FarChart`) and the two data facts
`FluxWords` (`FarOrder01`), `SlopeWords` (`FarBeyond`). Plan: `notes/lean/far-assembly-spec.md`.

For a.e. x ∈ Ω: if log r < bx 167 the mesh premise applies. Otherwise, off the axis x₂ = 0 and off finitely many circles
log r ∈ Kξ and rays θ ∈ Kθ (the lines of `tameH_interior`, `tameH_exterior`, `rest01_holo` and the two blend knots
bx 167, bx 174), with q = (ξ, θ) = (log r, θ(x)):

* `vnorm_baseFlowC_sub_polar`: λ_c|ΔC|₂ = λ_c e^{−ξ} pn(ΔDp) (p the matched stream);
* `blend_diff_le` with χ = rise(bx 167, bx 174): pn(ΔDp) ≤ (1 − χ)pn(ΔDI) + χ pn(ΔDE) + |χ'|(|ΔE| + |ΔI|), and
  for ξ > bx 174, χ = 1, χ' = 0;
* join (ξ < bx 174): `JoinSplineCertified`; |χ'| ≤ 15/(8(bx 174 − bx 167)) ≤ 15/4;
* exterior E = order01C + rest01C: `change01_le` (velocity .1), `order01_change` (stream 65), and the Cauchy step
  `rest_change` with Mv = 7.06853394e-08 + 1e-20, Mp = 8.04276122e-05 + 1e-20: on the charts (12/5)θe^{ξ/2} ≤ 9 from
  `ChartRestCertified` (i); beyond, rest01C = harm2C + W21C near q, `ChartRestCertified` (ii) and `W21_le`;
* ξ ≥ bx 167 > log 179000 (bx 167 = 6811101942426797/2^49, e^{bx 167} ≥ e^12(1 + d + d²/2) > 179000).

Total ≤ .101 + (15/4)(1/179000)(66 + .27506801) < .1025 ≤ .304937.
-/

noncomputable section
namespace Karman.Wake
open Real Filter MeasureTheory Metric Karman.Wake.Base Karman.Wake.BaseBound Karman.BaseC
open scoped Topology

/-! ## Numbers -/

lemma fa_LC_eq : LC = center := by
  unfold LC center; push_cast; norm_num

lemma fa_bx167 : bx 167 = 6811101942426797 / 2 ^ 49 := by
  have h : KnotLit.radial.getD 167 (0, 0) = (6811101942426797, 49) := by decide +kernel
  unfold bx; rw [if_pos (by norm_num), h]; simp only [dval]; norm_num

lemma fa_bx174 : bx 174 = 7107984177886919 / 2 ^ 49 := by
  have h : KnotLit.radial.getD 174 (0, 0) = (7107984177886919, 49) := by decide +kernel
  unfold bx; rw [if_pos (by norm_num), h]; simp only [dval]; norm_num

lemma fa_width : (1 / 2 : ℝ) ≤ bx 174 - bx 167 := by
  rw [fa_bx174, fa_bx167]; norm_num

lemma fa_log_le_bx167 : Real.log 179000 ≤ bx 167 := by
  have hd : (0 : ℝ) ≤ bx 167 - 12 := by rw [fa_bx167]; norm_num
  have h1 := Real.quadratic_le_exp_of_nonneg hd
  have h2 : (2.7182818283 : ℝ) ^ 12 ≤ Real.exp 12 := by
    have e : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 12
  have h3 : (179000 : ℝ) ≤ Real.exp (bx 167) := by
    have e : Real.exp (bx 167) = Real.exp 12 * Real.exp (bx 167 - 12) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    calc (179000 : ℝ) ≤ 2.7182818283 ^ 12 * (1 + (bx 167 - 12) + (bx 167 - 12) ^ 2 / 2) := by
          rw [fa_bx167]; norm_num
      _ ≤ _ := mul_le_mul h2 h1 (by nlinarith [sq_nonneg (bx 167 - 12)]) (Real.exp_pos _).le
  rw [← Real.log_exp (bx 167)]
  exact Real.log_le_log (by norm_num) h3

lemma fa_R_lt : (0.05 : ℝ) < center := by linarith [center_bounds01.1]

/-! ## Small facts about `pn` -/

lemma fa_pn_le (a b : ℂ) : pn a b ≤ ‖a‖ + ‖b‖ := sqrt_sq_add_le01 (norm_nonneg _) (norm_nonneg _)

lemma fa_pn_comm (a b : ℂ) : pn a b = pn b a := by unfold pn; rw [add_comm]

lemma fa_pn_nonneg (a b : ℂ) : 0 ≤ pn a b := Real.sqrt_nonneg _

/-! ## The rest of the exterior stream: bounds on the disc, then the Cauchy step -/

/-- On the charts (12/5)θe^{ξ/2} ≤ 9: `ChartRestCertified` (i). -/
lemma fa_rest_chart (hC : ChartRestCertified) {ξ θ : ℝ} (hξ : Real.log 179000 ≤ ξ) (hθ0 : 0 < θ) (hθπ : θ < π)
    (hv : (12 / 5 : ℝ) * θ * Real.exp (ξ / 2) ≤ 9) {z : ℂ} (hz : z ∈ ball (center : ℂ) 0.05)
    (hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ)) :
    Real.exp (-ξ) * pn (fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) (1, 0))
        (fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) (0, 1)) ≤ 7.06853394e-08 + 1e-20 ∧
      ‖rest01C z ξ θ‖ ≤ 8.04276122e-05 + 1e-20 := by
  obtain ⟨h1, h2⟩ := (hC z (ball_subset_closedBall hz) ξ θ hξ hθ0 hθπ).1 hv
  have hf := h1 hd
  unfold flatVel at hf
  refine ⟨?_, by linarith⟩
  exact (mul_le_mul_of_nonneg_left (fa_pn_le _ _) (Real.exp_pos _).le).trans (by linarith)

/-- The w₂₁ term is differentiable in (ξ, θ). -/
lemma fa_W21_diff (z : ℂ) (q : ℝ × ℝ) : DifferentiableAt ℝ (fun p : ℝ × ℝ => W21C z p.1 p.2) q := by
  unfold W21C
  have hy := differentiableAt_y01 z q
  have hx : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) q :=
    differentiableAt_ofReal_comp differentiableAt_fst
  exact (differentiableAt_cut01 q).mul ((((differentiableAt_t01 q).pow 2).mul hx).mul
    ((hy.const_mul (slopeC z)).mul (hy.pow 2).neg.cexp))

/-- Beyond the charts (12/5)θe^{ξ/2} > 9 (an open condition): rest01C = harm2C + W21C near q,
`ChartRestCertified` (ii) for harm2C and `W21_le` for W21C. -/
lemma fa_rest_beyond (hC : ChartRestCertified) (hS : SlopeWords) {ξ θ : ℝ} (hξ : Real.log 179000 ≤ ξ)
    (hθ0 : 0 < θ) (hθπ : θ < π) (hv : 9 < (12 / 5 : ℝ) * θ * Real.exp (ξ / 2)) {z : ℂ}
    (hz : z ∈ ball (center : ℂ) 0.05)
    (hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ)) :
    Real.exp (-ξ) * pn (fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) (1, 0))
        (fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) (0, 1)) ≤ 7.06853394e-08 + 1e-20 ∧
      ‖rest01C z ξ θ‖ ≤ 8.04276122e-05 + 1e-20 := by
  have ho : IsOpen {p : ℝ × ℝ | 9 < (12 / 5 : ℝ) * p.2 * Real.exp (p.1 / 2)} :=
    isOpen_lt continuous_const (by fun_prop)
  have hev : (fun p : ℝ × ℝ => rest01C z p.1 p.2) =ᶠ[𝓝 (ξ, θ)]
      fun p : ℝ × ℝ => harm2C z p.1 p.2 + W21C z p.1 p.2 := by
    filter_upwards [ho.mem_nhds hv] with p hp
    exact rest01C_beyond z (le_of_lt hp)
  have hWd : DifferentiableAt ℝ (fun p : ℝ × ℝ => W21C z p.1 p.2) (ξ, θ) := fa_W21_diff z _
  have hHd : DifferentiableAt ℝ (fun p : ℝ × ℝ => harm2C z p.1 p.2) (ξ, θ) := by
    have e : (fun p : ℝ × ℝ => harm2C z p.1 p.2) =ᶠ[𝓝 (ξ, θ)]
        fun p : ℝ × ℝ => rest01C z p.1 p.2 - W21C z p.1 p.2 := by
      filter_upwards [ho.mem_nhds hv] with p hp
      show harm2C z p.1 p.2 = rest01C z p.1 p.2 - W21C z p.1 p.2
      rw [rest01C_beyond z (le_of_lt hp)]; ring
    exact (hd.sub hWd).congr_of_eventuallyEq e
  have hD : fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) =
      fderiv ℝ (fun p : ℝ × ℝ => harm2C z p.1 p.2) (ξ, θ) +
        fderiv ℝ (fun p : ℝ × ℝ => W21C z p.1 p.2) (ξ, θ) :=
    ((hHd.hasFDerivAt.add hWd.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
  have hW10 : fderiv ℝ (fun p : ℝ × ℝ => W21C z p.1 p.2) (ξ, θ) (1, 0) = dW21ξ z ξ θ :=
    fderiv_e10_of_hasDerivAt hWd (hasDerivAt_W21_ξ z ξ θ)
  have hW01 : fderiv ℝ (fun p : ℝ × ℝ => W21C z p.1 p.2) (ξ, θ) (0, 1) = dW21θ z ξ θ :=
    fderiv_e01_of_hasDerivAt hWd (hasDerivAt_W21_θ z ξ θ)
  obtain ⟨hh1, hh2⟩ := (hC z (ball_subset_closedBall hz) ξ θ hξ hθ0 hθπ).2
  have hf := hh1 hHd
  unfold flatVel at hf
  have hz' : z ∈ closedBall (center : ℂ) 0.05000000002 :=
    closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hz)
  obtain ⟨hw1, hw2⟩ := W21_le hS hz' hξ hv.le
  have he := (Real.exp_pos (-ξ)).le
  refine ⟨?_, ?_⟩
  · rw [hD, add_apply, add_apply, hW10, hW01]
    have t1 := fa_pn_le (fderiv ℝ (fun p : ℝ × ℝ => harm2C z p.1 p.2) (ξ, θ) (1, 0) + dW21ξ z ξ θ)
      (fderiv ℝ (fun p : ℝ × ℝ => harm2C z p.1 p.2) (ξ, θ) (0, 1) + dW21θ z ξ θ)
    have t2 := norm_add_le (fderiv ℝ (fun p : ℝ × ℝ => harm2C z p.1 p.2) (ξ, θ) (1, 0)) (dW21ξ z ξ θ)
    have t3 := norm_add_le (fderiv ℝ (fun p : ℝ × ℝ => harm2C z p.1 p.2) (ξ, θ) (0, 1)) (dW21θ z ξ θ)
    have t4 := mul_le_mul_of_nonneg_left (show pn (fderiv ℝ (fun p : ℝ × ℝ => harm2C z p.1 p.2) (ξ, θ) (1, 0) +
        dW21ξ z ξ θ) (fderiv ℝ (fun p : ℝ × ℝ => harm2C z p.1 p.2) (ξ, θ) (0, 1) + dW21θ z ξ θ) ≤
        (‖fderiv ℝ (fun p : ℝ × ℝ => harm2C z p.1 p.2) (ξ, θ) (1, 0)‖ +
          ‖fderiv ℝ (fun p : ℝ × ℝ => harm2C z p.1 p.2) (ξ, θ) (0, 1)‖) +
          (‖dW21ξ z ξ θ‖ + ‖dW21θ z ξ θ‖) by linarith) he
    nlinarith
  · rw [rest01C_beyond z hv.le]
    linarith [norm_add_le (harm2C z ξ θ) (W21C z ξ θ)]

/-- The rest of the exterior stream at q, from the holomorphy of `rest01_holo`. -/
def RestGood (ξ θ : ℝ) : Prop :=
  (∀ z ∈ ball (center : ℂ) 0.05, DifferentiableAt ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ)) ∧
    DifferentiableOn ℂ (fun z => rest01C z ξ θ) (ball (center : ℂ) 0.05) ∧
    ∀ v, DifferentiableOn ℂ (fun z => fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) v)
      (ball (center : ℂ) 0.05)

/-- **The Cauchy change of the rest**, with the two bounds Mv, Mp. -/
lemma fa_rest_change (hC : ChartRestCertified) (hS : SlopeWords) {ξ θ : ℝ} (hξ : Real.log 179000 ≤ ξ)
    (hθ0 : 0 < θ) (hθπ : θ < π) (hR : RestGood ξ θ) {w : ℂ} (hw : ‖w - center‖ ≤ 0.04) :
    Real.exp (-ξ) * pn (fderiv ℝ (fun p : ℝ × ℝ => rest01C w p.1 p.2) (ξ, θ) (1, 0) -
          fderiv ℝ (fun p : ℝ × ℝ => rest01C (center : ℂ) p.1 p.2) (ξ, θ) (1, 0))
        (fderiv ℝ (fun p : ℝ × ℝ => rest01C w p.1 p.2) (ξ, θ) (0, 1) -
          fderiv ℝ (fun p : ℝ × ℝ => rest01C (center : ℂ) p.1 p.2) (ξ, θ) (0, 1)) ≤
        (7.06853394e-08 + 1e-20) / 0.01 * ‖w - center‖ ∧
    ‖rest01C w ξ θ - rest01C (center : ℂ) ξ θ‖ ≤ (8.04276122e-05 + 1e-20) / 0.01 * ‖w - center‖ := by
  have hb : ∀ z ∈ ball (center : ℂ) 0.05,
      Real.exp (-ξ) * pn (fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) (1, 0))
        (fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) (0, 1)) ≤ 7.06853394e-08 + 1e-20 ∧
      ‖rest01C z ξ θ‖ ≤ 8.04276122e-05 + 1e-20 := by
    intro z hz
    rcases le_or_gt ((12 / 5 : ℝ) * θ * Real.exp (ξ / 2)) 9 with hv | hv
    · exact fa_rest_chart hC hξ hθ0 hθπ hv hz (hR.1 z hz)
    · exact fa_rest_beyond hC hS hξ hθ0 hθπ hv hz (hR.1 z hz)
  exact rest_change hR.2.1 hR.2.2 (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2) hw

/-! ## The exterior stream: velocity and stream changes -/

lemma fa_balls {w : ℂ} (hw : w ∈ closedBall (center : ℂ) 0.04) :
    ‖w - center‖ ≤ 0.04 ∧ w ∈ ball (center : ℂ) 0.05 ∧ (center : ℂ) ∈ ball (center : ℂ) 0.05 := by
  have h := mem_closedBall.1 hw
  refine ⟨by rw [← dist_eq_norm]; exact h, mem_ball.2 (lt_of_le_of_lt h (by norm_num)), mem_ball_self (by norm_num)⟩

/-- The exterior velocity change: λ_c e^{−ξ} pn(ΔDE) ≤ .101|w − λ_c|. -/
lemma fa_ext_vel (hC : ChartRestCertified) (hW : FluxWords) (hS : SlopeWords) {ξ θ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) (hθ0 : 0 < θ) (hθπ : θ < π) (hR : RestGood ξ θ) {w : ℂ}
    (hw : w ∈ closedBall (center : ℂ) 0.04) :
    center * Real.exp (-ξ) * pn ((fderiv ℝ (fun p : ℝ × ℝ => exteriorC w p.1 p.2) (ξ, θ) -
        fderiv ℝ (fun p : ℝ × ℝ => exteriorC (center : ℂ) p.1 p.2) (ξ, θ)) (1, 0))
      ((fderiv ℝ (fun p : ℝ × ℝ => exteriorC w p.1 p.2) (ξ, θ) -
        fderiv ℝ (fun p : ℝ × ℝ => exteriorC (center : ℂ) p.1 p.2) (ξ, θ)) (0, 1)) ≤
      0.101 * ‖w - center‖ := by
  obtain ⟨hwn, hwb, hcb⟩ := fa_balls hw
  have hsplit : ∀ z ∈ ball (center : ℂ) 0.05, fderiv ℝ (fun p : ℝ × ℝ => exteriorC z p.1 p.2) (ξ, θ) =
      fderiv ℝ (fun p : ℝ × ℝ => order01C z p.1 p.2) (ξ, θ) +
        fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) := by
    intro z hz
    have e : (fun p : ℝ × ℝ => exteriorC z p.1 p.2) = fun p : ℝ × ℝ => order01C z p.1 p.2 + rest01C z p.1 p.2 := by
      funext p; exact exteriorC_split z p.1 p.2
    rw [e]
    exact ((differentiableAt_order01 z _).hasFDerivAt.add (hR.1 z hz).hasFDerivAt).fderiv
  have e2 : ∀ a b c d : ℂ, a + b - (c + d) = (a - c) + (b - d) := fun a b c d => by ring
  rw [hsplit w hwb, hsplit _ hcb, sub_apply, sub_apply,
    add_apply, add_apply, add_apply,
    add_apply, fderiv_order01_e10, fderiv_order01_e10, fderiv_order01_e01, fderiv_order01_e01,
    e2, e2]
  have h01 : center * Real.exp (-ξ) * pn (d01θ w ξ θ - d01θ center ξ θ) (d01ξ w ξ θ - d01ξ center ξ θ) ≤
      0.1 * ‖w - center‖ := change01_le hW hw hξ θ
  have hr := (fa_rest_change hC hS hξ hθ0 hθπ hR hwn).1
  obtain ⟨hc1, hc2⟩ := center_bounds01
  have hK : 0 ≤ center * Real.exp (-ξ) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hp := mul_le_mul_of_nonneg_left (pn_add (d01ξ w ξ θ - d01ξ center ξ θ) (d01θ w ξ θ - d01θ center ξ θ)
    (fderiv ℝ (fun p : ℝ × ℝ => rest01C w p.1 p.2) (ξ, θ) (1, 0) -
      fderiv ℝ (fun p : ℝ × ℝ => rest01C (center : ℂ) p.1 p.2) (ξ, θ) (1, 0))
    (fderiv ℝ (fun p : ℝ × ℝ => rest01C w p.1 p.2) (ξ, θ) (0, 1) -
      fderiv ℝ (fun p : ℝ × ℝ => rest01C (center : ℂ) p.1 p.2) (ξ, θ) (0, 1))) hK
  rw [fa_pn_comm (d01ξ w ξ θ - d01ξ center ξ θ)] at hp
  have hr' := mul_le_mul hc2 hr (mul_nonneg (Real.exp_pos _).le (fa_pn_nonneg _ _)) (by norm_num)
  have hwn0 := norm_nonneg (w - (center : ℂ))
  calc _ ≤ _ := hp
    _ = center * Real.exp (-ξ) * pn (d01θ w ξ θ - d01θ center ξ θ) (d01ξ w ξ θ - d01ξ center ξ θ) +
        center * (Real.exp (-ξ) * pn (fderiv ℝ (fun p : ℝ × ℝ => rest01C w p.1 p.2) (ξ, θ) (1, 0) -
          fderiv ℝ (fun p : ℝ × ℝ => rest01C (center : ℂ) p.1 p.2) (ξ, θ) (1, 0))
          (fderiv ℝ (fun p : ℝ × ℝ => rest01C w p.1 p.2) (ξ, θ) (0, 1) -
          fderiv ℝ (fun p : ℝ × ℝ => rest01C (center : ℂ) p.1 p.2) (ξ, θ) (0, 1))) := by ring
    _ ≤ 0.1 * ‖w - center‖ + 23.47 * ((7.06853394e-08 + 1e-20) / 0.01 * ‖w - center‖) :=
        add_le_add h01 hr'
    _ ≤ 0.101 * ‖w - center‖ := by linarith

/-- The exterior stream change: λ_c|ΔE| ≤ 66|w − λ_c|. -/
lemma fa_ext_str (hC : ChartRestCertified) (hW : FluxWords) (hS : SlopeWords) {ξ θ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) (hθ0 : 0 < θ) (hθπ : θ < π) (hR : RestGood ξ θ) {w : ℂ}
    (hw : w ∈ closedBall (center : ℂ) 0.04) :
    center * ‖exteriorC w ξ θ - exteriorC center ξ θ‖ ≤ 66 * ‖w - center‖ := by
  obtain ⟨hwn, -, -⟩ := fa_balls hw
  rw [exteriorC_split, exteriorC_split]
  have e : order01C w ξ θ + rest01C w ξ θ - (order01C center ξ θ + rest01C center ξ θ) =
      (order01C w ξ θ - order01C center ξ θ) + (rest01C w ξ θ - rest01C center ξ θ) := by ring
  rw [e]
  have h1 := order01_change hW hw hξ hθ0.le hθπ.le
  have h2 := (fa_rest_change hC hS hξ hθ0 hθπ hR hwn).2
  have h3 := norm_add_le (order01C w ξ θ - order01C center ξ θ) (rest01C w ξ θ - rest01C center ξ θ)
  obtain ⟨hc1, hc2⟩ := center_bounds01
  have hc0 : 0 ≤ center := by linarith
  have hwn0 := norm_nonneg (w - (center : ℂ))
  have h4 := mul_le_mul_of_nonneg_left h3 hc0
  have h5 := mul_le_mul hc2 h2 (norm_nonneg _) (by norm_num)
  nlinarith

/-! ## The blend on the join and beyond -/

/-- The arithmetic of the join: (1 − χ)·.0015649633 + χ·.101 + (15/4)(1/179000)(66 + .27506801) ≤ .304937. -/
lemma fa_arith_join {K C E X χ c pI pE e i a : ℝ} (hK : K = C * E) (hC0 : 0 ≤ C) (hE0 : 0 ≤ E)
    (hE : E ≤ 1 / 179000) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (hc : |c| ≤ 15 / 4) (he : 0 ≤ e) (hi : 0 ≤ i)
    (ha : 0 ≤ a) (hX : X ≤ (1 - χ) * pI + χ * pE + |c| * (e + i))
    (hpI : K * pI ≤ 0.0015649633 * a) (hpE : K * pE ≤ 0.101 * a) (heb : C * e ≤ 66 * a)
    (hib : C * i ≤ 0.27506801 * a) : K * X ≤ 0.304937 * a := by
  have hK0 : 0 ≤ K := hK ▸ mul_nonneg hC0 hE0
  have s1 := mul_le_mul_of_nonneg_left hX hK0
  have t1 : (1 - χ) * (K * pI) ≤ (1 - χ) * (0.0015649633 * a) := mul_le_mul_of_nonneg_left hpI (by linarith)
  have t2 : χ * (K * pE) ≤ χ * (0.101 * a) := mul_le_mul_of_nonneg_left hpE hχ0
  have t3 : |c| * E * (C * e + C * i) ≤ 15 / 4 * (1 / 179000) * (66 * a + 0.27506801 * a) :=
    mul_le_mul (mul_le_mul hc hE hE0 (by norm_num)) (add_le_add heb hib)
      (add_nonneg (mul_nonneg hC0 he) (mul_nonneg hC0 hi)) (by norm_num)
  have eq : K * ((1 - χ) * pI + χ * pE + |c| * (e + i)) =
      (1 - χ) * (K * pI) + χ * (K * pE) + |c| * E * (C * e + C * i) := by rw [hK]; ring
  have hχa : χ * a ≤ a := mul_le_of_le_one_left ha hχ1
  have hχa0 : 0 ≤ χ * a := mul_nonneg hχ0 ha
  nlinarith

/-- Beyond the join: χ = 1, χ' = 0. -/
lemma fa_arith_beyond {K X χ c pI pE e i a : ℝ} (hχ : χ = 1) (hc : c = 0)
    (hX : X ≤ (1 - χ) * pI + χ * pE + |c| * (e + i)) (hK0 : 0 ≤ K) (ha : 0 ≤ a)
    (hpE : K * pE ≤ 0.101 * a) : K * X ≤ 0.304937 * a := by
  rw [hχ, hc] at hX
  simp only [sub_self, zero_mul, one_mul, zero_add, abs_zero, add_zero] at hX
  nlinarith [mul_le_mul_of_nonneg_left hX hK0]

lemma fa_rise_mem {ξ : ℝ} (h1 : bx 167 < ξ) (h2 : ξ < bx 174) :
    0 ≤ rise (bx 167) (bx 174) ξ ∧ rise (bx 167) (bx 174) ξ ≤ 1 := by
  rw [rise_mid h1 h2]
  have hd : 0 < bx 174 - bx 167 := by linarith
  exact ⟨q5_nonneg01 (div_nonneg (by linarith) hd.le), q5_le_one01 ((div_le_one hd).2 (by linarith))⟩

/-- The matched stream is differentiable off the knots wherever I and E are. -/
lemma fa_matched_diff {z : ℂ} {ξ θ : ℝ} (h1 : ξ ≠ bx 167) (h2 : ξ ≠ bx 174)
    (hI : DifferentiableAt ℝ (fun p : ℝ × ℝ => interiorC z p.1 p.2) (ξ, θ))
    (hE : DifferentiableAt ℝ (fun p : ℝ × ℝ => exteriorC z p.1 p.2) (ξ, θ)) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => matchedC z p.1 p.2) (ξ, θ) :=
  (hasFDerivAt_blend (χ := rise (bx 167) (bx 174)) hI.hasFDerivAt hE.hasFDerivAt
    (rise_deriv_sharp (by linarith [fa_width]) h1 h2).1).differentiableAt

/-- **The far bound at q = (ξ, θ)**, ξ ≥ bx 167 off the knots and the lines. -/
lemma fa_point (hJ : JoinSplineCertified) (hC : ChartRestCertified) (hW : FluxWords) (hS : SlopeWords)
    {ξ θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) (hξ0 : bx 167 ≤ ξ) (hξ1 : ξ ≠ bx 167) (hξ2 : ξ ≠ bx 174)
    (hI : ∀ z ∈ ball (center : ℂ) 0.05, DifferentiableAt ℝ (fun p : ℝ × ℝ => interiorC z p.1 p.2) (ξ, θ))
    (hE : ∀ z ∈ ball (center : ℂ) 0.05, DifferentiableAt ℝ (fun p : ℝ × ℝ => exteriorC z p.1 p.2) (ξ, θ))
    (hR : RestGood ξ θ) {w : ℂ} (hw : w ∈ closedBall (center : ℂ) 0.04) :
    center * Real.exp (-ξ) * pn ((fderiv ℝ (fun p : ℝ × ℝ => matchedC w p.1 p.2) (ξ, θ) -
        fderiv ℝ (fun p : ℝ × ℝ => matchedC (center : ℂ) p.1 p.2) (ξ, θ)) (1, 0))
      ((fderiv ℝ (fun p : ℝ × ℝ => matchedC w p.1 p.2) (ξ, θ) -
        fderiv ℝ (fun p : ℝ × ℝ => matchedC (center : ℂ) p.1 p.2) (ξ, θ)) (0, 1)) ≤
      0.304937 * ‖w - center‖ := by
  obtain ⟨hwn, hwb, hcb⟩ := fa_balls hw
  have hlog : Real.log 179000 ≤ ξ := fa_log_le_bx167.trans hξ0
  have hwd := fa_width
  have hχ := rise_deriv_sharp (lo := bx 167) (hi := bx 174) (by linarith) hξ1 hξ2
  obtain ⟨hc1, -⟩ := center_bounds01
  have hC0 : 0 ≤ center := by linarith
  have hE0 : 0 ≤ Real.exp (-ξ) := (Real.exp_pos _).le
  have hEv := fa_ext_vel hC hW hS hlog hθ0 hθπ hR hw
  have ha := norm_nonneg (w - (center : ℂ))
  rcases lt_or_gt_of_ne hξ2 with hlt | hgt
  · have hA : bx 167 < ξ := lt_of_le_of_ne hξ0 (Ne.symm hξ1)
    obtain ⟨h0, h1⟩ := fa_rise_mem hA hlt
    have hb := blend_diff_le (q := (ξ, θ)) (χ := rise (bx 167) (bx 174))
      (c := deriv (rise (bx 167) (bx 174)) ξ) h0 h1 (hI w hwb).hasFDerivAt (hE w hwb).hasFDerivAt
      (hI _ hcb).hasFDerivAt (hE _ hcb).hasFDerivAt hχ.1
    have hJ' := hJ
    unfold JoinSplineCertified at hJ'
    rw [fa_LC_eq] at hJ'
    obtain ⟨hJv, hJp⟩ := hJ' ξ θ hξ0 hlt hθ0 hθπ w hw
    have hJv' := hJv (hI w hwb) (hI _ hcb)
    have hEs := fa_ext_str hC hW hS hlog hθ0 hθπ hR hw
    have hc : |deriv (rise (bx 167) (bx 174)) ξ| ≤ 15 / 4 := by
      refine hχ.2.trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact fa_arith_join rfl hC0 hE0 (t01_facts hlog).2.2.1 h0 h1 hc (norm_nonneg _) (norm_nonneg _) ha hb
      hJv' hEv hEs hJp
  · have hev : rise (bx 167) (bx 174) =ᶠ[𝓝 ξ] fun _ => 1 := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      exact rise_high (by linarith) hy.le
    have hd0 : deriv (rise (bx 167) (bx 174)) ξ = 0 := by rw [hev.deriv_eq, deriv_const]
    have hχ1 : rise (bx 167) (bx 174) ξ = 1 := rise_high (by linarith) hgt.le
    have hb := blend_diff_le (q := (ξ, θ)) (χ := rise (bx 167) (bx 174))
      (c := deriv (rise (bx 167) (bx 174)) ξ) (by rw [hχ1]; norm_num) (by rw [hχ1])
      (hI w hwb).hasFDerivAt (hE w hwb).hasFDerivAt (hI _ hcb).hasFDerivAt (hE _ hcb).hasFDerivAt hχ.1
    exact fa_arith_beyond hχ1 hd0 hb (mul_nonneg hC0 hE0) ha hEv

/-- The Cartesian form at x, through `vnorm_baseFlowC_sub_polar`. -/
lemma fa_vnorm {z w : ℂ} {x : Point} (hr : 1 < radius x) (hy : x.2 ≠ 0)
    (hdz : DifferentiableAt ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (Real.log (radius x), polarAngle x))
    (hdw : DifferentiableAt ℝ (fun q : ℝ × ℝ => matchedC w q.1 q.2) (Real.log (radius x), polarAngle x)) :
    vnorm (fun k => Base.baseFlowC w x k - Base.baseFlowC z x k) =
      Real.exp (-Real.log (radius x)) *
        pn ((fderiv ℝ (fun q : ℝ × ℝ => matchedC w q.1 q.2) (Real.log (radius x), polarAngle x) -
            fderiv ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (Real.log (radius x), polarAngle x)) (1, 0))
          ((fderiv ℝ (fun q : ℝ × ℝ => matchedC w q.1 q.2) (Real.log (radius x), polarAngle x) -
            fderiv ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (Real.log (radius x), polarAngle x)) (0, 1)) := by
  rw [vnorm_baseFlowC_sub_polar hr hy hdz hdw, Real.exp_neg, Real.exp_log (by linarith)]
  rfl

/-- **The far bound at x.** -/
lemma fa_x (hJ : JoinSplineCertified) (hC : ChartRestCertified) (hW : FluxWords) (hS : SlopeWords)
    {x : Point} (hr : 1 < radius x) (hy : x.2 ≠ 0) (hl : bx 167 ≤ Real.log (radius x))
    (h1 : Real.log (radius x) ≠ bx 167) (h2 : Real.log (radius x) ≠ bx 174)
    (hI : ∀ z ∈ ball (center : ℂ) 0.05, DifferentiableAt ℝ (fun p : ℝ × ℝ => interiorC z p.1 p.2)
      (Real.log (radius x), polarAngle x))
    (hE : ∀ z ∈ ball (center : ℂ) 0.05, DifferentiableAt ℝ (fun p : ℝ × ℝ => exteriorC z p.1 p.2)
      (Real.log (radius x), polarAngle x))
    (hR : RestGood (Real.log (radius x)) (polarAngle x)) {w : ℂ} (hw : w ∈ closedBall (center : ℂ) 0.04) :
    center * vnorm (fun k => Base.baseFlowC w x k - Base.baseFlowC (center : ℂ) x k) ≤
      0.304937 * ‖w - center‖ := by
  obtain ⟨-, hwb, hcb⟩ := fa_balls hw
  have hq := strip_mem hr hy
  rw [fa_vnorm hr hy (fa_matched_diff h1 h2 (hI _ hcb) (hE _ hcb)) (fa_matched_diff h1 h2 (hI w hwb) (hE w hwb)),
    ← mul_assoc]
  exact fa_point hJ hC hW hS hq.2.1 hq.2.2 hl h1 h2 hI hE hR hw

end Karman.Wake

/-! ## The theorem -/

namespace Karman.BaseC
open Real Filter MeasureTheory Metric Karman.Wake Karman.Wake.Base Karman.Wake.BaseBound

/-- **`BaseChangeCertified` from its certified parts.** The mesh premise (strips 0–166), the join spline premise
(strips 167–173), the chart premise for the orders ≥ 2 of the exterior stream, and the two data facts (flux and
slope words) give the (b) premise λ_c|C(w)(x) − C(λ_c)(x)|₂ ≤ .304937|w − λ_c| for a.e. x ∈ Ω and |w − λ_c| ≤ .04.
The exterior estimates (order 0/1, Cauchy step, beyond the charts, blend, polar form) are Lean theorems. -/
theorem baseChange_of_premises (hM : MeshChangeCertified) (hJ : JoinSplineCertified)
    (hC : ChartRestCertified) (hW : FluxWords) (hS : SlopeWords) : BaseChangeCertified := by
  have hRl : (0.05 : ℝ) < center := fa_R_lt
  obtain ⟨K1, L1, C1, -, hT1⟩ := tameH_interior center 0.05
  obtain ⟨K2, L2, C2, -, hT2⟩ := tameH_exterior (l := center) (R := 0.05) (by norm_num) hRl
  obtain ⟨K3, L3, hT3⟩ := rest01_holo (R := 0.05) (by norm_num) hRl
  have a2 : ∀ᵐ x ∂(volume : Measure Point), x ∉ {x : Point | x.2 = 0} :=
    measure_eq_zero_iff_ae_notMem.1 volume_snd_eq_zero
  have a3 : ∀ᵐ x ∂(volume : Measure Point), ∀ c ∈ K1 ∪ K2 ∪ K3 ∪ {bx 167, bx 174},
      x ∉ {x : Point | radius x = Real.exp c} :=
    (eventually_all_finset _).2 fun c _ => measure_eq_zero_iff_ae_notMem.1 (volume_radius_eq _)
  have a4 : ∀ᵐ x ∂(volume : Measure Point), ∀ c ∈ L1 ∪ L2 ∪ L3, x ∉ {x : Point | polarAngle x = c} :=
    (eventually_all_finset _).2 fun c _ => measure_eq_zero_iff_ae_notMem.1 (volume_polarAngle_eq _)
  have hM' := hM
  unfold MeshChangeCertified at hM'
  rw [fa_LC_eq] at hM'
  unfold BaseChangeCertified
  rw [fa_LC_eq]
  filter_upwards [hM', a2, a3, a4] with x hMx h2 h3 h4
  intro hΩ w hw
  by_cases hl : Real.log (radius x) < bx 167
  · exact hMx hΩ hl w hw
  have hr : 1 < radius x := hΩ
  have hr0 : 0 < radius x := by linarith
  have hy : x.2 ≠ 0 := h2
  have hξ : ∀ c ∈ K1 ∪ K2 ∪ K3 ∪ {bx 167, bx 174}, Real.log (radius x) ≠ c := fun c hc he =>
    h3 c hc (by show radius x = Real.exp c; rw [← he, Real.exp_log hr0])
  have hθ : ∀ c ∈ L1 ∪ L2 ∪ L3, polarAngle x ≠ c := fun c hc he => h4 c hc he
  have hq := strip_mem hr hy
  have m1 : Real.log (radius x) ∉ K1 := fun h => hξ _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))) rfl
  have m2 : Real.log (radius x) ∉ K2 := fun h => hξ _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))) rfl
  have m3 : Real.log (radius x) ∉ K3 := fun h => hξ _
    (Finset.mem_union_left _ (Finset.mem_union_right _ h)) rfl
  have k1 : Real.log (radius x) ≠ bx 167 := fun h => hξ _
    (Finset.mem_union_right _ (by simp)) h
  have k2 : Real.log (radius x) ≠ bx 174 := fun h => hξ _
    (Finset.mem_union_right _ (by simp)) h
  have n1 : polarAngle x ∉ L1 := fun h => hθ _
    (Finset.mem_union_left _ (Finset.mem_union_left _ h)) rfl
  have n2 : polarAngle x ∉ L2 := fun h => hθ _
    (Finset.mem_union_left _ (Finset.mem_union_right _ h)) rfl
  have n3 : polarAngle x ∉ L3 := fun h => hθ _ (Finset.mem_union_right _ h) rfl
  exact fa_x hJ hC hW hS hr hy (not_lt.1 hl) k1 k2
    (fun z hz => ((hT1 _ hq m1 n1).2.2 z hz).1) (fun z hz => ((hT2 _ hq m2 n2).2.2 z hz).1)
    (hT3 _ hq m3 n3) hw

end Karman.BaseC

#print axioms Karman.Wake.fa_log_le_bx167
#print axioms Karman.Wake.fa_width
#print axioms Karman.Wake.fa_rest_change
#print axioms Karman.Wake.fa_ext_vel
#print axioms Karman.Wake.fa_ext_str
#print axioms Karman.Wake.fa_point
#print axioms Karman.BaseC.baseChange_of_premises
