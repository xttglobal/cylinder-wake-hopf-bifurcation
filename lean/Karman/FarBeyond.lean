import Karman.FarOrder01
import Karman.FarChart
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The order-0/1 stream change, and the exterior stream beyond the last chart

`notes/lean/far-beyond-done.md`; plan `notes/lean/far-base-plan.md`, items 1 and 3. The literals 4 and 1e-20 of
`wake.cpp:165–171` (`../karman` fb00dd7), written estimates of `notes/rigour/base.md` 825–879.

1. `order01_stream_le`: ‖order01C z ξ θ‖ ≤ 4 on |z − λ_c| ≤ 3/2, ξ ≥ log 179000, 0 ≤ θ ≤ π (the paper's stream bound 4);
   `order01_change`: λ_c‖order01C w ξ θ − order01C λ_c ξ θ‖ ≤ 65|w − λ_c| for |w − λ_c| ≤ .04 (Cauchy on radius 1.46).
   The restriction 0 ≤ θ ≤ π is needed: h₀ is linear in θ, so no bound uniform in all real θ holds.
2. Beyond the charts (bθe^{ξ/2} ≥ 9, b = 12/5, |z − λ_c| ≤ .05000000002, ξ ≥ log 179000): the term
   `W21C` = (1 − rise(π/4, π/2, θ))·t²ξ·slope(z)·y·e^{−y²} (the w₂₁ summand of `rest01C`) has ‖W21C‖ ≤ 1e-20 and
   e^{−ξ}(‖∂_ξ W21C‖ + ‖∂_θ W21C‖) ≤ 1e-20 (`W21_le`), with `hasDerivAt_W21_θ`, `hasDerivAt_W21_ξ`; there
   `polynomialPacketC = 0` (`packet_beyond`) and `rest01C = harm2C + W21C` (`rest01C_beyond`; `harm2C`, `rest01C_eq`
   from `FarChart`).
   The slope coefficients enter as the data hypothesis `SlopeWords` (seven words of the exterior file, `#guard`).
-/

noncomputable section
namespace Karman.BaseC
open Real Karman.Wake.Base Metric Filter
open scoped Topology

open private phase from Karman.BaseExterior
open private b from Karman.BaseExterior
open private exteriorWords digit readHex dyadic from Karman.BaseData

/-! ## 1. The order-0/1 stream: bound and change -/

theorem differentiableOn_order01 (ξ θ : ℝ) :
    DifferentiableOn ℂ (fun z => order01C z ξ θ) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have h2z : (2 : ℂ) * z ≠ 0 := mul_ne_zero two_ne_zero (ne_zero_of_re_pos hz')
  have p0 : DifferentiableAt ℂ (fun z => h0C z θ) z :=
    ((differentiable_fluxC z).mul_const _).div (differentiableAt_id.const_mul (2 : ℂ)) h2z
  have p1 : DifferentiableAt ℂ (fun z => (t01 ξ : ℂ) * h1C z θ) z :=
    (((differentiableAt_amplitudeC hz').neg.mul_const _).mul_const _).const_mul _
  have p2 : DifferentiableAt ℂ (fun z => (cut01 θ : ℂ) * (w0C z (y01 z ξ θ) + (t01 ξ : ℂ) * w1C z (y01 z ξ θ))) z :=
    ((da_w0C ξ θ hz').add ((da_w1C ξ θ hz').const_mul _)).const_mul _
  exact ((p0.add p1).add p2).differentiableWithinAt

/-- **The stream bound 4** of base.md on the disc |z − λ_c| ≤ 3/2 (0 ≤ θ ≤ π). -/
theorem order01_stream_le (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) {ξ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) : ‖order01C z ξ θ‖ ≤ 4 := by
  obtain ⟨h0, -, -, ht, -⟩ := t01_facts hξ
  obtain ⟨g1, -, -, er, erc, -, -⟩ := sector01 (sec_y01 hz ξ θ)
  obtain ⟨-, -, -, -, erc2, -, -⟩ := sector01 (sec_y201 hz ξ θ)
  have hF := norm_flux01 hW hz
  have hA := norm_amp01 hW hz
  have hn := (disc01 hz).2.1
  have w0 := norm_w0C01 z _ hF hn erc
  have w1 := norm_w1C01 z _ hA erc2 g1 er
  have hh1 := norm_h1C01 z θ hA
  have hlin : ‖(((1 - θ / π) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have : θ / π ≤ 1 := (div_le_one pi_pos).2 hθπ
    have : 0 ≤ θ / π := div_nonneg hθ0 pi_pos.le
    constructor <;> linarith
  have e0 : ‖h0C z θ‖ ≤ 0.8 := by
    unfold h0C
    simp only [norm_div, norm_mul, Complex.norm_two]
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul hF hlin (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 35)
    linarith
  have e1 : ‖(t01 ξ : ℂ) * h1C z θ‖ ≤ 0.00237 * 2 := by
    rw [norm_mul, Complex.norm_of_nonneg h0.le]
    exact mul_le_mul ht hh1 (norm_nonneg _) (by norm_num)
  have e2 : ‖(cut01 θ : ℂ) * (w0C z (y01 z ξ θ) + (t01 ξ : ℂ) * w1C z (y01 z ξ θ))‖ ≤
      1 * (2.5 + 0.00237 * 8) := by
    rw [norm_mul]
    refine mul_le_mul (norm_cut01 θ) ((norm_add_le _ _).trans (add_le_add w0 ?_)) (norm_nonneg _) zero_le_one
    rw [norm_mul, Complex.norm_of_nonneg h0.le]
    exact mul_le_mul ht w1 (norm_nonneg _) (by norm_num)
  unfold order01C
  calc _ ≤ ‖h0C z θ‖ + ‖(t01 ξ : ℂ) * h1C z θ‖ +
        ‖(cut01 θ : ℂ) * (w0C z (y01 z ξ θ) + (t01 ξ : ℂ) * w1C z (y01 z ξ θ))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 4 := by linarith

/-- **Statement 1.** The order-0/1 stream change: λ_c‖Δ order01C‖ ≤ 65|w − λ_c| (base.md: 24·4/1.46). -/
theorem order01_change (hW : FluxWords) {w : ℂ} (hw : w ∈ closedBall (center : ℂ) 0.04) {ξ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    center * ‖order01C w ξ θ - order01C center ξ θ‖ ≤ 65 * ‖w - center‖ := by
  have h := change_of_bound01 (f := fun z => order01C z ξ θ) (M := 4) (differentiableOn_order01 ξ θ)
    (fun z hz => order01_stream_le hW hz hξ hθ0 hθπ) hw
  obtain ⟨hc1, hc2⟩ := center_bounds01
  have hwn := norm_nonneg (w - center)
  have hd := norm_nonneg (order01C w ξ θ - order01C center ξ θ)
  calc center * ‖order01C w ξ θ - order01C center ξ θ‖ ≤ 23.47 * (4 / 1.46 * ‖w - center‖) :=
        mul_le_mul hc2 h hd (by norm_num)
    _ ≤ 65 * ‖w - center‖ := by linarith

/-! ## 2. Beyond the charts -/

/-- The w₂₁ wake term of `rest01C`: (1 − rise(π/4, π/2, θ))·t²ξ·slope(z)·y·e^{−y²}. -/
def W21C (z : ℂ) (ξ θ : ℝ) : ℂ :=
  (cut01 θ : ℂ) * ((t01 ξ : ℂ) ^ 2 * (ξ : ℂ) * (slopeC z * y01 z ξ θ * Complex.exp (-(y01 z ξ θ ^ 2))))

/-- For v = bθ/t ≥ 9 the packet vanishes (its cutoff 1 − rise(7, 9, v) is 0). -/
theorem packet_beyond (z : ℂ) {ξ θ t : ℝ} (hv : 9 ≤ 12 / 5 * θ / t) : polynomialPacketC z ξ θ t = 0 := by
  have hb : (b : ℝ) = 12 / 5 := rfl
  have h : rise 7 9 (b * θ / t) = 1 := by
    rw [hb]; exact rise_high (by linarith) hv
  simp only [polynomialPacketC, h, sub_self, Complex.ofReal_zero, zero_mul]

lemma t01_mul_exp (ξ : ℝ) : Real.exp (ξ / 2) * t01 ξ = 1 := by
  unfold t01; rw [← Real.exp_add, show ξ / 2 + -ξ / 2 = 0 by ring, Real.exp_zero]

/-- Beyond the charts the remainder is the harmonic part plus W21. -/
theorem rest01C_beyond (z : ℂ) {ξ θ : ℝ} (hv : 9 ≤ 12 / 5 * θ * Real.exp (ξ / 2)) :
    rest01C z ξ θ = harm2C z ξ θ + W21C z ξ θ := by
  have ht := t01_pos ξ
  have e : 12 / 5 * θ / t01 ξ = 12 / 5 * θ * Real.exp (ξ / 2) := by
    rw [div_eq_iff ht.ne', mul_assoc, t01_mul_exp, mul_one]
  have h' : 9 ≤ 12 / 5 * θ / Real.exp (-ξ / 2) := by
    show 9 ≤ 12 / 5 * θ / t01 ξ
    rw [e]; exact hv
  have := rest01C_eq z ξ θ
  rw [packet_beyond z (t := Real.exp (-ξ / 2)) h', add_zero] at this
  exact this

/-! ### Derivatives of W21 -/

/-- d/dy (S y e^{−y²}) = S(1 − 2y²)e^{−y²}. -/
def PD01 (S y : ℂ) : ℂ := S * ((1 - 2 * y ^ 2) * Complex.exp (-(y ^ 2)))

lemma hasDerivAt_P01 (S y : ℂ) :
    HasDerivAt (fun x : ℂ => S * x * Complex.exp (-(x ^ 2))) (PD01 S y) y := by
  have h := ((hasDerivAt_id' y).const_mul S).mul (hasDerivAt_gauss y)
  refine h.congr_deriv ?_
  unfold PD01; ring

/-- ∂_θ W21. -/
def dW21θ (z : ℂ) (ξ θ : ℝ) : ℂ :=
  (cutD01 θ : ℂ) * ((t01 ξ : ℂ) ^ 2 * (ξ : ℂ) * (slopeC z * y01 z ξ θ * Complex.exp (-(y01 z ξ θ ^ 2)))) +
  (cut01 θ : ℂ) * ((t01 ξ : ℂ) ^ 2 * (ξ : ℂ) *
    (PD01 (slopeC z) (y01 z ξ θ) * (sqrtC z / (2 * (t01 ξ : ℂ)))))

/-- ∂_ξ W21. -/
def dW21ξ (z : ℂ) (ξ θ : ℝ) : ℂ :=
  (cut01 θ : ℂ) * ((-(t01 ξ : ℂ) ^ 2 * (ξ : ℂ) + (t01 ξ : ℂ) ^ 2 * 1) *
      (slopeC z * y01 z ξ θ * Complex.exp (-(y01 z ξ θ ^ 2))) +
    (t01 ξ : ℂ) ^ 2 * (ξ : ℂ) * (PD01 (slopeC z) (y01 z ξ θ) * (y01 z ξ θ / 2)))

theorem hasDerivAt_W21_θ (z : ℂ) (ξ θ : ℝ) : HasDerivAt (fun θ => W21C z ξ θ) (dW21θ z ξ θ) θ := by
  have hP' := (hasDerivAt_P01 (slopeC z) (y01 z ξ θ)).comp θ (hasDerivAt_y01_θ z ξ θ)
  have hP : HasDerivAt (fun θ => slopeC z * y01 z ξ θ * Complex.exp (-(y01 z ξ θ ^ 2)))
      (PD01 (slopeC z) (y01 z ξ θ) * (sqrtC z / (2 * (t01 ξ : ℂ)))) θ := hP'
  exact (hasDerivAt_cut01C θ).mul (hP.const_mul ((t01 ξ : ℂ) ^ 2 * (ξ : ℂ)))

lemma hasDerivAt_t01sq (ξ : ℝ) : HasDerivAt (fun ξ => (t01 ξ : ℂ) ^ 2) (-(t01 ξ : ℂ) ^ 2) ξ := by
  have h := (hasDerivAt_t01C ξ).pow 2
  refine h.congr_deriv ?_
  norm_num; ring

theorem hasDerivAt_W21_ξ (z : ℂ) (ξ θ : ℝ) : HasDerivAt (fun ξ => W21C z ξ θ) (dW21ξ z ξ θ) ξ := by
  have hP' := (hasDerivAt_P01 (slopeC z) (y01 z ξ θ)).comp ξ (hasDerivAt_y01_ξ z ξ θ)
  have hP : HasDerivAt (fun ξ => slopeC z * y01 z ξ θ * Complex.exp (-(y01 z ξ θ ^ 2)))
      (PD01 (slopeC z) (y01 z ξ θ) * (y01 z ξ θ / 2)) ξ := hP'
  have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 ξ := by
    simpa using (hasDerivAt_id' ξ).ofReal_comp
  exact (((hasDerivAt_t01sq ξ).mul hx).mul hP).const_mul (cut01 θ : ℂ)

/-! ### The slope words -/

/-- The seven words of column 0 of the exterior file (the slope coefficients): sign digit, exponent, numerator.
A data fact; the kernel never reads the string. Checked by the `#guard` below. -/
def SlopeWords : Prop :=
  digit exteriorWords 0 = 1 ∧ readHex exteriorWords 1 3 = 67 ∧
    readHex exteriorWords 4 16 = 18088472164882625787 ∧
  digit exteriorWords 21 = 1 ∧ readHex exteriorWords 22 3 = 78 ∧
    readHex exteriorWords 25 16 = 10765197931121264709 ∧
  digit exteriorWords 42 = 0 ∧ readHex exteriorWords 43 3 = 87 ∧
    readHex exteriorWords 46 16 = 5359704418128807951 ∧
  digit exteriorWords 63 = 1 ∧ readHex exteriorWords 64 3 = 96 ∧
    readHex exteriorWords 67 16 = 2857020534083565769 ∧
  digit exteriorWords 84 = 0 ∧ readHex exteriorWords 85 3 = 107 ∧
    readHex exteriorWords 88 16 = 6223357896429373695 ∧
  digit exteriorWords 105 = 0 ∧ readHex exteriorWords 106 3 = 111 ∧
    readHex exteriorWords 109 16 = 10814956131036017469 ∧
  digit exteriorWords 126 = 1 ∧ readHex exteriorWords 127 3 = 122 ∧
    readHex exteriorWords 130 16 = 12710274786910176587

-- `SlopeWords` holds for the pinned file (compiled evaluation at elaboration; the kernel never reads the string).
#guard digit exteriorWords 0 == 1 && readHex exteriorWords 1 3 == 67 &&
  readHex exteriorWords 4 16 == 18088472164882625787 &&
  digit exteriorWords 21 == 1 && readHex exteriorWords 22 3 == 78 &&
  readHex exteriorWords 25 16 == 10765197931121264709 &&
  digit exteriorWords 42 == 0 && readHex exteriorWords 43 3 == 87 &&
  readHex exteriorWords 46 16 == 5359704418128807951 &&
  digit exteriorWords 63 == 1 && readHex exteriorWords 64 3 == 96 &&
  readHex exteriorWords 67 16 == 2857020534083565769 &&
  digit exteriorWords 84 == 0 && readHex exteriorWords 85 3 == 107 &&
  readHex exteriorWords 88 16 == 6223357896429373695 &&
  digit exteriorWords 105 == 0 && readHex exteriorWords 106 3 == 111 &&
  readHex exteriorWords 109 16 == 10814956131036017469 &&
  digit exteriorWords 126 == 1 && readHex exteriorWords 127 3 == 122 &&
  readHex exteriorWords 130 16 == 12710274786910176587

lemma abs_dyadic_slope01 (h : SlopeWords) :
    |dyadic exteriorWords 0| ≤ 18088472164882625787 / 2 ^ 67 ∧
    |dyadic exteriorWords 1| ≤ 10765197931121264709 / 2 ^ 78 ∧
    |dyadic exteriorWords 2| ≤ 5359704418128807951 / 2 ^ 87 ∧
    |dyadic exteriorWords 3| ≤ 2857020534083565769 / 2 ^ 96 ∧
    |dyadic exteriorWords 4| ≤ 6223357896429373695 / 2 ^ 107 ∧
    |dyadic exteriorWords 5| ≤ 10814956131036017469 / 2 ^ 111 ∧
    |dyadic exteriorWords 6| ≤ 12710274786910176587 / 2 ^ 122 := by
  obtain ⟨a0, b0, c0, a1, b1, c1, a2, b2, c2, a3, b3, c3, a4, b4, c4, a5, b5, c5, a6, b6, c6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [dyadic] <;>
    norm_num [a0, b0, c0, a1, b1, c1, a2, b2, c2, a3, b3, c3, a4, b4, c4, a5, b5, c5, a6, b6, c6]

/-- |slope| ≤ 1 on the chart disc |z − λ_c| ≤ .05000000002 (Σ|c_k|(r/H)^k = .1226…). -/
lemma norm_slope01 (hS : SlopeWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) 0.05000000002) :
    ‖slopeC z‖ ≤ 1 := by
  have hd : ‖z - (center : ℂ)‖ ≤ 0.05000000002 := by rw [← dist_eq_norm]; exact hz
  have hwid : (0 : ℝ) < width := by norm_num [width]
  have hq : ‖(z - (center : ℂ)) / (width : ℂ)‖ ≤ 2.01 := by
    rw [norm_div, Complex.norm_of_nonneg hwid.le, div_le_iff₀ hwid]
    have : (0.05000000002 : ℝ) ≤ 2.01 * width := by norm_num [width]
    linarith
  have key : ‖slopeC z‖ ≤ ∑ k ∈ Finset.range 7, |dyadic exteriorWords k| * 2.01 ^ k := by
    unfold slopeC exteriorSeriesC
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Nat.mul_zero, Nat.zero_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq k) (abs_nonneg _)
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := abs_dyadic_slope01 hS
  refine key.trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith

/-! ### Bounds beyond the charts -/

lemma exp61_ge : (1e26 : ℝ) ≤ Real.exp 61 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 61 = Real.exp 1 ^ 61 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (1e26 : ℝ) ≤ 2.7 ^ 61 := by norm_num
    _ ≤ Real.exp 1 ^ 61 := pow_le_pow_left₀ (by norm_num) h1 61

/-- For u ≥ 82: P e^{−u} ≤ 1e-24 whenever 0 ≤ P ≤ 100(1 + u/4 + u²/32). -/
lemma tiny01 {u P : ℝ} (hu : 82 ≤ u) (_hP0 : 0 ≤ P) (hP : P ≤ 100 * (1 + u / 4 + u ^ 2 / 32)) :
    P * Real.exp (-u) ≤ 1e-24 := by
  have hq : 1 + u / 4 + (u / 4) ^ 2 / 2 ≤ Real.exp (u / 4) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have h61 : Real.exp 61 ≤ Real.exp (3 * u / 4) := Real.exp_le_exp.2 (by linarith)
  have hsplit : Real.exp u = Real.exp (u / 4) * Real.exp (3 * u / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE := exp61_ge
  have hQ : 0 ≤ 1 + u / 4 + u ^ 2 / 32 := by nlinarith
  have hlow : (1 + u / 4 + u ^ 2 / 32) * 1e26 ≤ Real.exp u := by
    rw [hsplit]
    have : 1 + u / 4 + u ^ 2 / 32 ≤ Real.exp (u / 4) := by linarith
    exact mul_le_mul this (hE.trans h61) (by norm_num) (Real.exp_pos _).le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
  linarith

lemma re_y2_01 (z : ℂ) (ξ θ : ℝ) : ((y01 z ξ θ) ^ 2).re = z.re * (θ / (2 * t01 ξ)) ^ 2 := by
  rw [y01_eq, mul_pow, sqrtC_sq, ← Complex.ofReal_pow, Complex.re_mul_ofReal]

lemma small_sub01 {z : ℂ} (hz : z ∈ closedBall (center : ℂ) 0.05000000002) :
    z ∈ closedBall (center : ℂ) (3 / 2) :=
  closedBall_subset_closedBall (by norm_num) hz

/-- Beyond the charts Re y² ≥ 82. -/
lemma re_y2_ge01 {z : ℂ} (hz : z ∈ closedBall (center : ℂ) 0.05000000002) {ξ θ : ℝ}
    (hv : 9 ≤ 12 / 5 * θ * Real.exp (ξ / 2)) : 82 ≤ ((y01 z ξ θ) ^ 2).re := by
  have ht := t01_pos ξ
  have hre : 23.4 ≤ z.re := by
    have := re_pos_of_mem_closedBall hz
    have := center_bounds01.1
    linarith
  have hθt : 3.75 * t01 ξ ≤ θ := by
    have e := t01_mul_exp ξ
    have : θ = θ * Real.exp (ξ / 2) * t01 ξ := by rw [mul_assoc, e, mul_one]
    have h2 : 3.75 ≤ θ * Real.exp (ξ / 2) := by linarith
    nlinarith
  have hr : 1.875 ≤ θ / (2 * t01 ξ) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hr2 : 3.515625 ≤ (θ / (2 * t01 ξ)) ^ 2 := by nlinarith
  rw [re_y2_01]
  nlinarith

lemma t2xi_le01 {ξ : ℝ} (hξ : Real.log 179000 ≤ ξ) :
    0 ≤ ξ ∧ t01 ξ ^ 2 * ξ ≤ 1 ∧ t01 ξ * ξ ≤ 2 ∧ t01 ξ ^ 2 ≤ 1 := by
  obtain ⟨h0, h2, -, -, ht1⟩ := t01_facts hξ
  have hξ0 : 0 ≤ ξ := le_trans (Real.log_nonneg (by norm_num)) hξ
  have a : ξ + 1 ≤ Real.exp ξ := Real.add_one_le_exp ξ
  have a2 : ξ / 2 + 1 ≤ Real.exp (ξ / 2) := Real.add_one_le_exp (ξ / 2)
  have m1 : Real.exp (-ξ) * Real.exp ξ = 1 := by rw [← Real.exp_add]; simp
  have m2 := t01_mul_exp ξ
  refine ⟨hξ0, ?_, ?_, by nlinarith⟩
  · rw [h2]
    have := mul_le_mul_of_nonneg_left (show ξ ≤ Real.exp ξ by linarith) (Real.exp_pos (-ξ)).le
    linarith
  · have := mul_le_mul_of_nonneg_left (show ξ ≤ 2 * Real.exp (ξ / 2) by linarith) h0.le
    nlinarith

/-- The y-atoms beyond the charts: x e^{−u}, (1 + 2x²)e^{−u}, x(1 + 2x²)e^{−u} ≤ 1e-24 (x = |y|, u = Re y²). -/
lemma atoms_beyond01 {z : ℂ} (hz : z ∈ closedBall (center : ℂ) 0.05000000002) {ξ θ : ℝ}
    (hv : 9 ≤ 12 / 5 * θ * Real.exp (ξ / 2)) :
    ‖y01 z ξ θ‖ * ‖Complex.exp (-(y01 z ξ θ ^ 2))‖ ≤ 1e-24 ∧
    (1 + 2 * ‖y01 z ξ θ‖ ^ 2) * ‖Complex.exp (-(y01 z ξ θ ^ 2))‖ ≤ 1e-24 ∧
    ‖y01 z ξ θ‖ * (1 + 2 * ‖y01 z ξ θ‖ ^ 2) * ‖Complex.exp (-(y01 z ξ θ ^ 2))‖ ≤ 1e-24 := by
  have hu := re_y2_ge01 hz hv
  have hs := sec_y01 (small_sub01 hz) ξ θ
  have hn : ‖Complex.exp (-(y01 z ξ θ ^ 2))‖ = Real.exp (-((y01 z ξ θ) ^ 2).re) := by
    rw [Complex.norm_exp, Complex.neg_re]
  rw [hn]
  set u := ((y01 z ξ θ) ^ 2).re
  set x := ‖y01 z ξ θ‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx2 : x ^ 2 ≤ 1.25 * u := by linarith
  have hx1 : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have hu0 : 0 ≤ u := by linarith
  refine ⟨tiny01 hu hx0 (by nlinarith), tiny01 hu (by positivity) (by nlinarith), tiny01 hu (by positivity) ?_⟩
  have : x * (1 + 2 * x ^ 2) ≤ (1 + 1.25 * u) * (1 + 2.5 * u) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  nlinarith

lemma norm_PD01 (S y : ℂ) :
    ‖PD01 S y‖ ≤ ‖S‖ * ((1 + 2 * ‖y‖ ^ 2) * ‖Complex.exp (-(y ^ 2))‖) := by
  unfold PD01
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_pow, Complex.norm_two]

/-- **Statement 2.** Beyond the charts W21 and its velocity are below 1e-20. -/
theorem W21_le (hS : SlopeWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) 0.05000000002) {ξ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) {θ : ℝ} (hv : 9 ≤ 12 / 5 * θ * Real.exp (ξ / 2)) :
    ‖W21C z ξ θ‖ ≤ 1e-20 ∧
    Real.exp (-ξ) * (‖dW21ξ z ξ θ‖ + ‖dW21θ z ξ θ‖) ≤ 1e-20 := by
  obtain ⟨h0, h2, -, -, -⟩ := t01_facts hξ
  obtain ⟨hξ0, tx, tξ, t2⟩ := t2xi_le01 hξ
  obtain ⟨a1, a2, a3⟩ := atoms_beyond01 hz hv
  obtain ⟨-, -, hs5⟩ := sqrt01 (small_sub01 hz)
  have hS1 := norm_slope01 hS hz
  set y := y01 z ξ θ with hy
  set g := Complex.exp (-(y ^ 2)) with hg
  set S := slopeC z with hSdef
  set T := t01 ξ with hT
  have nT2 : ‖(T : ℂ) ^ 2‖ = T ^ 2 := by rw [norm_pow, Complex.norm_of_nonneg h0.le]
  have nξ : ‖(ξ : ℂ)‖ = ξ := Complex.norm_of_nonneg hξ0
  -- the common factor ‖S y g‖ ≤ 1e-24
  have hSyg : ‖S * y * g‖ ≤ 1e-24 := by
    rw [norm_mul, norm_mul]
    have := mul_le_mul hS1 a1 (by positivity) zero_le_one
    linarith
  have hK : ‖(T : ℂ) ^ 2 * (ξ : ℂ)‖ ≤ 1 := by rw [norm_mul, nT2, nξ]; exact tx
  have hPD : ‖PD01 S y‖ ≤ 1e-24 := by
    refine (norm_PD01 S y).trans ?_
    have := mul_le_mul hS1 a2 (by positivity) zero_le_one
    linarith
  have hPDy : ‖PD01 S y‖ * ‖y‖ ≤ 1e-24 := by
    have := mul_le_mul_of_nonneg_right (norm_PD01 S y) (norm_nonneg y)
    have h3 := mul_le_mul hS1 a3 (by positivity) zero_le_one
    nlinarith
  refine ⟨?_, ?_⟩
  · unfold W21C
    rw [← hy, ← hg, ← hSdef, ← hT, norm_mul]
    calc _ ≤ 1 * (1 * 1e-24) := mul_le_mul (norm_cut01 θ)
          ((norm_mul_le _ _).trans (mul_le_mul hK hSyg (norm_nonneg _) zero_le_one)) (norm_nonneg _) zero_le_one
      _ ≤ 1e-20 := by norm_num
  · -- ∂_ξ
    have dξ : ‖dW21ξ z ξ θ‖ ≤ 3e-24 := by
      unfold dW21ξ
      rw [← hy, ← hg, ← hSdef, ← hT, norm_mul]
      have c1 : ‖-(T : ℂ) ^ 2 * (ξ : ℂ) + (T : ℂ) ^ 2 * 1‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_neg, nT2, nξ, mul_one, nT2]
        linarith
      have c2 : ‖(T : ℂ) ^ 2 * (ξ : ℂ) * (PD01 S y * (y / 2))‖ ≤ 1e-24 := by
        have hin : ‖PD01 S y * (y / 2)‖ ≤ 1e-24 := by
          rw [norm_mul, norm_div, Complex.norm_two]
          have := mul_nonneg (norm_nonneg (PD01 S y)) (norm_nonneg y)
          linarith
        calc _ ≤ ‖(T : ℂ) ^ 2 * (ξ : ℂ)‖ * ‖PD01 S y * (y / 2)‖ := norm_mul_le _ _
          _ ≤ 1 * 1e-24 := mul_le_mul hK hin (norm_nonneg _) zero_le_one
          _ = 1e-24 := by norm_num
      have c3 : ‖(-(T : ℂ) ^ 2 * (ξ : ℂ) + (T : ℂ) ^ 2 * 1) * (S * y * g)‖ ≤ 2 * 1e-24 := by
        rw [norm_mul]; exact mul_le_mul c1 hSyg (norm_nonneg _) (by norm_num)
      calc _ ≤ 1 * (2 * 1e-24 + 1e-24) :=
            mul_le_mul (norm_cut01 θ) ((norm_add_le _ _).trans (add_le_add c3 c2)) (norm_nonneg _) zero_le_one
        _ = 3e-24 := by norm_num
    -- ∂_θ
    have dθ : ‖dW21θ z ξ θ‖ ≤ 8e-24 := by
      unfold dW21θ
      rw [← hy, ← hg, ← hSdef, ← hT]
      have c1 : ‖(cutD01 θ : ℂ) * ((T : ℂ) ^ 2 * (ξ : ℂ) * (S * y * g))‖ ≤ 3 * (1 * 1e-24) := by
        rw [norm_mul]
        exact mul_le_mul (norm_cutD01 θ) ((norm_mul_le _ _).trans
          (mul_le_mul hK hSyg (norm_nonneg _) zero_le_one)) (norm_nonneg _) (by norm_num)
      have ha : ‖sqrtC z / (2 * (T : ℂ))‖ = ‖sqrtC z‖ / (2 * T) := by
        rw [norm_div, norm_mul, Complex.norm_two, Complex.norm_of_nonneg h0.le]
      have c2 : ‖(cut01 θ : ℂ) * ((T : ℂ) ^ 2 * (ξ : ℂ) * (PD01 S y * (sqrtC z / (2 * (T : ℂ)))))‖ ≤
          5 * 1e-24 := by
        have hT0 : T ≠ 0 := h0.ne'
        have hKa : ‖(T : ℂ) ^ 2 * (ξ : ℂ) * (PD01 S y * (sqrtC z / (2 * (T : ℂ))))‖ =
            T ^ 2 * ξ * (‖PD01 S y‖ * (‖sqrtC z‖ / (2 * T))) := by
          rw [norm_mul, norm_mul, norm_mul, nT2, nξ, ha]
        have e : T ^ 2 * ξ * (‖PD01 S y‖ * (‖sqrtC z‖ / (2 * T))) = (T * ξ) * ‖PD01 S y‖ * ‖sqrtC z‖ / 2 := by
          field_simp
        rw [norm_mul, hKa, e]
        have p1 : (T * ξ) * ‖PD01 S y‖ ≤ 2 * 1e-24 :=
          mul_le_mul tξ hPD (norm_nonneg _) (by norm_num)
        have p2 : (T * ξ) * ‖PD01 S y‖ * ‖sqrtC z‖ ≤ 2 * 1e-24 * 5 :=
          mul_le_mul p1 hs5 (norm_nonneg _) (by norm_num)
        have hc := norm_cut01 θ
        have q : 0 ≤ (T * ξ) * ‖PD01 S y‖ * ‖sqrtC z‖ / 2 := by
          have : 0 ≤ T * ξ := mul_nonneg h0.le hξ0
          positivity
        calc _ ≤ 1 * ((T * ξ) * ‖PD01 S y‖ * ‖sqrtC z‖ / 2) := mul_le_mul hc le_rfl q zero_le_one
          _ ≤ 5 * 1e-24 := by linarith
      calc _ ≤ ‖(cutD01 θ : ℂ) * ((T : ℂ) ^ 2 * (ξ : ℂ) * (S * y * g))‖ +
            ‖(cut01 θ : ℂ) * ((T : ℂ) ^ 2 * (ξ : ℂ) * (PD01 S y * (sqrtC z / (2 * (T : ℂ)))))‖ :=
            norm_add_le _ _
        _ ≤ 8e-24 := by linarith
    have he : Real.exp (-ξ) ≤ 1 := by rw [← h2]; exact t2
    have hsum : 0 ≤ ‖dW21ξ z ξ θ‖ + ‖dW21θ z ξ θ‖ := by positivity
    calc _ ≤ 1 * (‖dW21ξ z ξ θ‖ + ‖dW21θ z ξ θ‖) := mul_le_mul he le_rfl hsum zero_le_one
      _ ≤ 1e-20 := by linarith

/-- Control: the slope coefficient sum on the chart disc exceeds .12, so the bound 1 is crude, not vacuous. -/
theorem ctrl_slope_sum_gt : (0.12 : ℝ) < 18088472164882625787 / 2 ^ 67 := by norm_num

end Karman.BaseC

#print axioms Karman.BaseC.order01_stream_le
#print axioms Karman.BaseC.order01_change
#print axioms Karman.BaseC.rest01C_beyond
#print axioms Karman.BaseC.hasDerivAt_W21_θ
#print axioms Karman.BaseC.hasDerivAt_W21_ξ
#print axioms Karman.BaseC.W21_le
