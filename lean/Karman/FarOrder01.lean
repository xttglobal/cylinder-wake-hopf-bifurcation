import Karman.BaseHoloExt
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Orders 0 and 1 of the exterior stream: velocity and change over the parameter disc

`notes/lean/far-order01-done.md`. The written estimate of `../karman` (fb00dd7) `notes/rigour/base.md`, section
"Change of base over the parameter disc" (lines 825–848), for the leading orders of the exterior stream.

* `order01C z ξ θ = h₀ + t h₁ + χ(θ)(w₀ + t w₁)`, t = e^{−ξ/2}, y = √z θ/(2t), χ = 1 − rise(π/4, π/2, ·): exactly the
  order-0/1 summands of `harmonicC` and `elementaryCore`; `exteriorC_split`: `exteriorC = order01C + rest01C`.
* `d01θ`, `d01ξ`: closed formulas with `hasDerivAt_order01_θ`, `hasDerivAt_order01_ξ` (all real ξ, θ, all z).
* `differentiableOn_d01θ`, `differentiableOn_d01ξ`: holomorphic in z on Re z > 0 (hence on the disc |z − λ_c| < 3/2).
* `velocity01_le`: for |z − λ_c| ≤ 3/2, ξ ≥ log 179000 and every real θ,
  e^{−ξ} √(|∂_θ|² + |∂_ξ|²) ≤ 0.006.
* `change01_le`: for |w − λ_c| ≤ 0.04, λ_c e^{−ξ} √(|Δ∂_θ|² + |Δ∂_ξ|²) ≤ 0.1 |w − λ_c| (Cauchy on discs of radius 1.46
  about the points of the small disc, then the mean value inequality).

The flux polynomial F = `fluxC` has its six coefficients in the pinned spline file, which the kernel never reads.
They enter as the named data hypothesis `FluxWords` (the sign digit, exponent and numerator of the six words), checked
here at elaboration by `#guard` (compiled evaluation), as `BaseData` checks the knot tables.
-/

noncomputable section
namespace Karman.BaseC
open Real Karman.Wake.Base Metric Filter
open scoped Topology

open private phase from Karman.BaseExterior
open private splineWords digit readHex dyadic from Karman.BaseData

/-! ## 1. The order-0/1 stream and the split -/

/-- The angular cutoff χ(θ) = 1 − rise(π/4, π/2, θ) of the wake orders. -/
def cut01 (θ : ℝ) : ℝ := 1 - rise (π / 4) (π / 2) θ
/-- χ′(θ). -/
def cutD01 (θ : ℝ) : ℝ := -deriv (rise (π / 4) (π / 2)) θ
/-- t = e^{−ξ/2}. -/
def t01 (ξ : ℝ) : ℝ := Real.exp (-ξ / 2)
/-- y = √z θ/(2t). -/
def y01 (z : ℂ) (ξ θ : ℝ) : ℂ := sqrtC z * (θ : ℂ) / (2 * (t01 ξ : ℂ))

def h0C (z : ℂ) (θ : ℝ) : ℂ := fluxC z * ((1 - θ / π : ℝ) : ℂ) / (2 * z)
def h1C (z : ℂ) (θ : ℝ) : ℂ := -amplitudeC z * (√(π / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)
def w0C (z y : ℂ) : ℂ := -fluxC z * erfcC y / (2 * z)
def w1C (z y : ℂ) : ℂ :=
  amplitudeC z * ((√(π / 2) : ℂ) * erfcC ((√2 : ℂ) * y) + (√π : ℂ) / 2 * Complex.exp (-(y ^ 2)) * erfC y)

/-- The order-0/1 exterior stream. -/
def order01C (z : ℂ) (ξ θ : ℝ) : ℂ :=
  h0C z θ + (t01 ξ : ℂ) * h1C z θ +
    (cut01 θ : ℂ) * (w0C z (y01 z ξ θ) + (t01 ξ : ℂ) * w1C z (y01 z ξ θ))

/-- The remaining summands of the exterior stream: harmonic orders 2–6, the t²ξ w₂₁ wake term, the packet. -/
def rest01C (z : ℂ) (ξ θ : ℝ) : ℂ :=
  let t := Real.exp (-ξ / 2)
  let w : ℂ := (ξ : ℂ) + Complex.I * ((θ - π : ℝ) : ℂ)
  let y := sqrtC z * (θ : ℂ) / (2 * (t : ℂ))
  (∑ j ∈ Finset.Ico (2 : ℕ) 7,
    let rot := Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ) / 2)
    (t : ℂ) ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
      potentialC z j m * (((rot * phase j * w ^ m).re : ℝ) : ℂ)) +
  ((1 - rise (π / 4) (π / 2) θ : ℝ) : ℂ) *
    ((t : ℂ) ^ 2 * (ξ : ℂ) * (slopeC z * y * Complex.exp (-(y ^ 2)))) +
  polynomialPacketC z ξ θ t

/-- **Statement 1.** The exterior stream is the order-0/1 stream plus the rest. -/
theorem exteriorC_split (z : ℂ) (ξ θ : ℝ) : exteriorC z ξ θ = order01C z ξ θ + rest01C z ξ θ := by
  simp only [exteriorC, harmonicC, elementaryC, elementaryCore, order01C, rest01C, h0C, h1C, w0C, w1C, y01,
    t01, cut01]
  ring

/-! ## 2. The cutoff -/

lemma q5_nonneg01 {z : ℝ} (h0 : 0 ≤ z) : 0 ≤ q5 z := by
  have e : q5 z = z ^ 3 * (6 * (z - 5 / 4) ^ 2 + 5 / 8) := by unfold q5; ring
  rw [e]; exact mul_nonneg (pow_nonneg h0 3) (by positivity)

lemma q5_le_one01 {z : ℝ} (h1 : z ≤ 1) : q5 z ≤ 1 := by
  have e : 1 - q5 z = (1 - z) ^ 3 * (6 * (z + 1 / 4) ^ 2 + 5 / 8) := by unfold q5; ring
  have : 0 ≤ 1 - q5 z := by rw [e]; exact mul_nonneg (pow_nonneg (by linarith) 3) (by positivity)
  linarith

lemma rise_mem01 (θ : ℝ) : 0 ≤ rise (π / 4) (π / 2) θ ∧ rise (π / 4) (π / 2) θ ≤ 1 := by
  by_cases h1 : θ ≤ π / 4
  · rw [rise_low h1]; norm_num
  by_cases h2 : π / 2 ≤ θ
  · rw [rise_high (not_le.1 h1) h2]; norm_num
  rw [rise_mid (not_le.1 h1) (not_le.1 h2)]
  have hd : 0 < π / 2 - π / 4 := by linarith [pi_pos]
  exact ⟨q5_nonneg01 (div_nonneg (by linarith [not_le.1 h1]) hd.le),
    q5_le_one01 ((div_le_one hd).2 (by linarith [not_le.1 h2]))⟩

lemma norm_cut01 (θ : ℝ) : ‖((cut01 θ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  unfold cut01
  have := rise_mem01 θ
  constructor <;> linarith [this.1, this.2]

lemma abs_q5'_le01 {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : |q5' z| ≤ 2 := by
  have e : q5' z = 30 * (z * (1 - z)) ^ 2 := by unfold q5'; ring
  have a : 0 ≤ z * (1 - z) := mul_nonneg h0 (by linarith)
  have b : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
  have c : (z * (1 - z)) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ a b 2
  rw [e, abs_of_nonneg (by positivity)]
  linarith

/-- rise(π/4, π/2) is differentiable everywhere with |rise′| ≤ 3. -/
lemma rise_cut01 (θ : ℝ) : HasDerivAt (rise (π / 4) (π / 2)) (deriv (rise (π / 4) (π / 2)) θ) θ ∧
    |deriv (rise (π / 4) (π / 2)) θ| ≤ 3 := by
  have hlt : π / 4 < π / 2 := by linarith [pi_pos]
  by_cases hl : θ = π / 4
  · subst hl
    have h := hasDerivAt_rise_lo hlt
    rw [h.deriv]; exact ⟨h, by norm_num⟩
  by_cases hh : θ = π / 2
  · subst hh
    have h := hasDerivAt_rise_hi hlt
    rw [h.deriv]; exact ⟨h, by norm_num⟩
  refine ⟨(rise_pw _ _ θ hl hh).1.hasDerivAt, ?_⟩
  rcases lt_or_gt_of_ne hl with h1 | h1
  · have e : rise (π / 4) (π / 2) =ᶠ[𝓝 θ] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds h1] with y hy
      exact rise_low hy.le
    rw [e.deriv_eq, deriv_const, abs_zero]; norm_num
  rcases lt_or_gt_of_ne hh with h2 | h2
  · have e : rise (π / 4) (π / 2) =ᶠ[𝓝 θ] fun y => q5 ((y - π / 4) / (π / 2 - π / 4)) := by
      filter_upwards [eventually_gt_nhds h1, eventually_lt_nhds h2] with y hy1 hy2
      exact rise_mid hy1 hy2
    have hd := hasDerivAt_q5_affine (π / 4) (π / 2) θ
    have hpos : 0 < π / 2 - π / 4 := by linarith
    rw [e.deriv_eq, hd.deriv, abs_mul, abs_of_pos (div_pos one_pos hpos)]
    have hq := abs_q5'_le01 (z := (θ - π / 4) / (π / 2 - π / 4)) (div_nonneg (by linarith) hpos.le)
      ((div_le_one hpos).2 (by linarith))
    have hinv : 1 / (π / 2 - π / 4) ≤ 3 / 2 := by
      rw [div_le_iff₀ hpos]; linarith [pi_gt_three]
    calc |q5' ((θ - π / 4) / (π / 2 - π / 4))| * (1 / (π / 2 - π / 4)) ≤ 2 * (3 / 2) :=
          mul_le_mul hq hinv (div_pos one_pos hpos).le (by norm_num)
      _ = 3 := by norm_num
  · have e : rise (π / 4) (π / 2) =ᶠ[𝓝 θ] fun _ => 1 := by
      filter_upwards [eventually_gt_nhds h1, eventually_gt_nhds h2] with y hy1 hy2
      exact rise_high hy1 hy2.le
    rw [e.deriv_eq, deriv_const, abs_zero]; norm_num

lemma hasDerivAt_cut01C (θ : ℝ) : HasDerivAt (fun θ => ((cut01 θ : ℝ) : ℂ)) ((cutD01 θ : ℝ) : ℂ) θ := by
  have h : HasDerivAt cut01 (cutD01 θ) θ := ((rise_cut01 θ).1).const_sub 1
  exact h.ofReal_comp

lemma norm_cutD01 (θ : ℝ) : ‖((cutD01 θ : ℝ) : ℂ)‖ ≤ 3 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold cutD01
  rw [abs_neg]
  exact (rise_cut01 θ).2

/-! ## 3. Complex derivatives in y -/

/-- erf′(w) = (2/√π) e^{−w²}. -/
def erfD (w : ℂ) : ℂ := ((2 / √π : ℝ) : ℂ) * Complex.exp (-(w ^ 2))

def w0D (z y : ℂ) : ℂ := fluxC z * erfD y / (2 * z)
def w1D (z y : ℂ) : ℂ :=
  amplitudeC z * (-((√(π / 2) : ℂ) * (√2 : ℂ) * erfD ((√2 : ℂ) * y)) -
    (√π : ℂ) * y * Complex.exp (-(y ^ 2)) * erfC y + (√π : ℂ) / 2 * Complex.exp (-(y ^ 2)) * erfD y)

lemma hasDerivAt_erfcC01 (w : ℂ) : HasDerivAt erfcC (-erfD w) w :=
  (hasDerivAt_erfC w).const_sub 1

lemma hasDerivAt_w0C (z y : ℂ) : HasDerivAt (w0C z) (w0D z y) y := by
  have h := ((hasDerivAt_erfcC01 y).const_mul (-fluxC z)).div_const (2 * z)
  refine h.congr_deriv ?_
  unfold w0D; ring

lemma hasDerivAt_w1C (z y : ℂ) : HasDerivAt (w1C z) (w1D z y) y := by
  have hl : HasDerivAt (fun x : ℂ => (√2 : ℂ) * x) ((√2 : ℂ) * 1) y := (hasDerivAt_id' y).const_mul _
  have ha : HasDerivAt (fun x => erfcC ((√2 : ℂ) * x)) (-erfD ((√2 : ℂ) * y) * ((√2 : ℂ) * 1)) y :=
    (hasDerivAt_erfcC01 _).comp y hl
  have hg : HasDerivAt (fun x : ℂ => Complex.exp (-(x ^ 2))) (-(2 * y) * Complex.exp (-(y ^ 2))) y :=
    hasDerivAt_gauss y
  have hb : HasDerivAt (fun x => (√π : ℂ) / 2 * Complex.exp (-(x ^ 2)) * erfC x)
      ((√π : ℂ) / 2 * (-(2 * y) * Complex.exp (-(y ^ 2))) * erfC y +
        (√π : ℂ) / 2 * Complex.exp (-(y ^ 2)) * erfD y) y :=
    (hg.const_mul ((√π : ℂ) / 2)).mul (hasDerivAt_erfC y)
  have h := ((ha.const_mul (√(π / 2) : ℂ)).add hb).const_mul (amplitudeC z)
  refine h.congr_deriv ?_
  unfold w1D; ring

/-! ## 4. The two real derivatives (statement 2) -/

def pθ1 (z : ℂ) : ℂ := fluxC z * ((-(1 / π) : ℝ) : ℂ) / (2 * z)
def pθ2 (z : ℂ) (ξ θ : ℝ) : ℂ :=
  (t01 ξ : ℂ) * (-amplitudeC z * (√(π / 2) : ℂ) * ((-(Real.sin (θ / 2) / 2) : ℝ) : ℂ))
def pθ3 (z : ℂ) (ξ θ : ℝ) : ℂ :=
  (cutD01 θ : ℂ) * (w0C z (y01 z ξ θ) + (t01 ξ : ℂ) * w1C z (y01 z ξ θ))
def pθ4 (z : ℂ) (ξ θ : ℝ) : ℂ :=
  (cut01 θ : ℂ) * (w0D z (y01 z ξ θ) * (sqrtC z / (2 * (t01 ξ : ℂ))) +
    (t01 ξ : ℂ) * (w1D z (y01 z ξ θ) * (sqrtC z / (2 * (t01 ξ : ℂ)))))

/-- ∂_θ of the order-0/1 stream. -/
def d01θ (z : ℂ) (ξ θ : ℝ) : ℂ := pθ1 z + pθ2 z ξ θ + (pθ3 z ξ θ + pθ4 z ξ θ)

def pξ1 (z : ℂ) (ξ θ : ℝ) : ℂ := ((-(t01 ξ) / 2 : ℝ) : ℂ) * h1C z θ
def pξ2 (z : ℂ) (ξ θ : ℝ) : ℂ :=
  (cut01 θ : ℂ) * (w0D z (y01 z ξ θ) * (y01 z ξ θ / 2) +
    (((-(t01 ξ) / 2 : ℝ) : ℂ) * w1C z (y01 z ξ θ) + (t01 ξ : ℂ) * (w1D z (y01 z ξ θ) * (y01 z ξ θ / 2))))

/-- ∂_ξ of the order-0/1 stream. -/
def d01ξ (z : ℂ) (ξ θ : ℝ) : ℂ := pξ1 z ξ θ + pξ2 z ξ θ

lemma hasDerivAt_y01_θ (z : ℂ) (ξ θ : ℝ) :
    HasDerivAt (fun θ => y01 z ξ θ) (sqrtC z / (2 * (t01 ξ : ℂ))) θ := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := by
    simpa using (hasDerivAt_id' θ).ofReal_comp
  have h := (h1.const_mul (sqrtC z)).div_const (2 * (t01 ξ : ℂ))
  refine h.congr_deriv ?_
  ring

/-- **Statement 2 (θ).** -/
theorem hasDerivAt_order01_θ (z : ℂ) (ξ θ : ℝ) :
    HasDerivAt (fun θ => order01C z ξ θ) (d01θ z ξ θ) θ := by
  have hy := hasDerivAt_y01_θ z ξ θ
  have hw0 : HasDerivAt (fun θ => w0C z (y01 z ξ θ))
      (w0D z (y01 z ξ θ) * (sqrtC z / (2 * (t01 ξ : ℂ)))) θ :=
    (hasDerivAt_w0C z (y01 z ξ θ)).comp θ hy
  have hw1 : HasDerivAt (fun θ => w1C z (y01 z ξ θ))
      (w1D z (y01 z ξ θ) * (sqrtC z / (2 * (t01 ξ : ℂ)))) θ :=
    (hasDerivAt_w1C z (y01 z ξ θ)).comp θ hy
  have hW := hw0.add (hw1.const_mul (t01 ξ : ℂ))
  have hc := (hasDerivAt_cut01C θ).mul hW
  have hlin : HasDerivAt (fun θ : ℝ => ((1 - θ / π : ℝ) : ℂ)) ((-(1 / π) : ℝ) : ℂ) θ :=
    (((hasDerivAt_id' θ).div_const π).const_sub 1).ofReal_comp
  have h0 : HasDerivAt (fun θ => h0C z θ) (fluxC z * ((-(1 / π) : ℝ) : ℂ) / (2 * z)) θ :=
    (hlin.const_mul (fluxC z)).div_const (2 * z)
  have hcos : HasDerivAt (fun θ : ℝ => ((Real.cos (θ / 2) : ℝ) : ℂ))
      ((-(Real.sin (θ / 2) / 2) : ℝ) : ℂ) θ := by
    have h := (Real.hasDerivAt_cos (θ / 2)).comp θ ((hasDerivAt_id' θ).div_const 2)
    have h' : HasDerivAt (fun θ : ℝ => Real.cos (θ / 2)) (-(Real.sin (θ / 2) / 2)) θ :=
      h.congr_deriv (by ring)
    exact h'.ofReal_comp
  have h1 : HasDerivAt (fun θ => (t01 ξ : ℂ) * h1C z θ)
      ((t01 ξ : ℂ) * (-amplitudeC z * (√(π / 2) : ℂ) * ((-(Real.sin (θ / 2) / 2) : ℝ) : ℂ))) θ :=
    (hcos.const_mul (-amplitudeC z * (√(π / 2) : ℂ))).const_mul (t01 ξ : ℂ)
  exact (h0.add h1).add hc

lemma hasDerivAt_t01 (ξ : ℝ) : HasDerivAt t01 (-(t01 ξ) / 2) ξ := by
  have h := (Real.hasDerivAt_exp (-ξ / 2)).comp ξ ((hasDerivAt_id' ξ).neg.div_const 2)
  refine h.congr_deriv ?_
  unfold t01; ring

lemma hasDerivAt_t01C (ξ : ℝ) : HasDerivAt (fun ξ => (t01 ξ : ℂ)) ((-(t01 ξ) / 2 : ℝ) : ℂ) ξ :=
  (hasDerivAt_t01 ξ).ofReal_comp

lemma t01_pos (ξ : ℝ) : 0 < t01 ξ := Real.exp_pos _

lemma hasDerivAt_y01_ξ (z : ℂ) (ξ θ : ℝ) : HasDerivAt (fun ξ => y01 z ξ θ) (y01 z ξ θ / 2) ξ := by
  have ht : (t01 ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (t01_pos ξ).ne'
  have hd : HasDerivAt (fun ξ => 2 * (t01 ξ : ℂ)) (2 * ((-(t01 ξ) / 2 : ℝ) : ℂ)) ξ :=
    (hasDerivAt_t01C ξ).const_mul 2
  have hne : 2 * (t01 ξ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero ht
  have h := (hasDerivAt_const ξ (sqrtC z * (θ : ℂ))).div hd hne
  refine h.congr_deriv ?_
  unfold y01
  push_cast
  field_simp
  try ring

/-- **Statement 2 (ξ).** -/
theorem hasDerivAt_order01_ξ (z : ℂ) (ξ θ : ℝ) :
    HasDerivAt (fun ξ => order01C z ξ θ) (d01ξ z ξ θ) ξ := by
  have hy := hasDerivAt_y01_ξ z ξ θ
  have hw0' := (hasDerivAt_w0C z (y01 z ξ θ)).comp ξ hy
  have hw1' := (hasDerivAt_w1C z (y01 z ξ θ)).comp ξ hy
  have hw0 : HasDerivAt (fun ξ => w0C z (y01 z ξ θ)) (w0D z (y01 z ξ θ) * (y01 z ξ θ / 2)) ξ := hw0'
  have hw1 : HasDerivAt (fun ξ => w1C z (y01 z ξ θ)) (w1D z (y01 z ξ θ) * (y01 z ξ θ / 2)) ξ := hw1'
  have hW := (hw0.add ((hasDerivAt_t01C ξ).mul hw1)).const_mul (cut01 θ : ℂ)
  have h1 := (hasDerivAt_t01C ξ).mul_const (h1C z θ)
  have h := ((hasDerivAt_const ξ (h0C z θ)).add h1).add hW
  refine h.congr_deriv ?_
  unfold d01ξ pξ1 pξ2; ring

/-! ## 5. Holomorphy in z (statement 3) -/

lemma differentiable_erfcC01 : Differentiable ℂ erfcC := fun w =>
  ((differentiableAt_const (1 : ℂ)).sub (differentiable_erfC w) : DifferentiableAt ℂ (fun w => 1 - erfC w) w)

lemma differentiable_erfD01 : Differentiable ℂ erfD := by
  unfold erfD; fun_prop

lemma da_y01 (ξ θ : ℝ) {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (fun z => y01 z ξ θ) z :=
  ((differentiableAt_sqrtC hz).mul_const _).div_const _

lemma da_gauss01 {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (fun z => Complex.exp (-(f z ^ 2))) z :=
  (hf.pow 2).neg.cexp

lemma da_w0C (ξ θ : ℝ) {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (fun z => w0C z (y01 z ξ θ)) z := by
  have hy := da_y01 ξ θ hz
  have h2z : (2 : ℂ) * z ≠ 0 := mul_ne_zero two_ne_zero (ne_zero_of_re_pos hz)
  exact ((differentiable_fluxC z).neg.mul ((differentiable_erfcC01 _).comp z hy)).div
    (differentiableAt_id.const_mul (2 : ℂ)) h2z

lemma da_w1C (ξ θ : ℝ) {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (fun z => w1C z (y01 z ξ θ)) z := by
  have hy := da_y01 ξ θ hz
  have h1 : DifferentiableAt ℂ (fun z => erfcC ((√2 : ℂ) * y01 z ξ θ)) z :=
    (differentiable_erfcC01 _).comp z (hy.const_mul _)
  have h2 : DifferentiableAt ℂ (fun z => Complex.exp (-(y01 z ξ θ ^ 2))) z := da_gauss01 hy
  have h3 : DifferentiableAt ℂ (fun z => erfC (y01 z ξ θ)) z := (differentiable_erfC _).comp z hy
  exact (differentiableAt_amplitudeC hz).mul ((h1.const_mul _).add ((h2.const_mul _).mul h3))

lemma da_w0D (ξ θ : ℝ) {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (fun z => w0D z (y01 z ξ θ)) z := by
  have hy := da_y01 ξ θ hz
  have h2z : (2 : ℂ) * z ≠ 0 := mul_ne_zero two_ne_zero (ne_zero_of_re_pos hz)
  exact ((differentiable_fluxC z).mul ((differentiable_erfD01 _).comp z hy)).div
    (differentiableAt_id.const_mul (2 : ℂ)) h2z

lemma da_w1D (ξ θ : ℝ) {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (fun z => w1D z (y01 z ξ θ)) z := by
  have hy := da_y01 ξ θ hz
  have hE2 : DifferentiableAt ℂ (fun z => erfD ((√2 : ℂ) * y01 z ξ θ)) z :=
    (differentiable_erfD01 _).comp z (hy.const_mul _)
  have hg : DifferentiableAt ℂ (fun z => Complex.exp (-(y01 z ξ θ ^ 2))) z := da_gauss01 hy
  have her : DifferentiableAt ℂ (fun z => erfC (y01 z ξ θ)) z := (differentiable_erfC _).comp z hy
  have hE : DifferentiableAt ℂ (fun z => erfD (y01 z ξ θ)) z := (differentiable_erfD01 _).comp z hy
  exact (differentiableAt_amplitudeC hz).mul
    (((hE2.const_mul _).neg.sub (((hy.const_mul _).mul hg).mul her)).add ((hg.const_mul _).mul hE))

/-- **Statement 3 (θ).** z ↦ ∂_θ is holomorphic on Re z > 0. -/
theorem differentiableOn_d01θ (ξ θ : ℝ) :
    DifferentiableOn ℂ (fun z => d01θ z ξ θ) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have h2z : (2 : ℂ) * z ≠ 0 := mul_ne_zero two_ne_zero (ne_zero_of_re_pos hz')
  have hs : DifferentiableAt ℂ (fun z => sqrtC z / (2 * (t01 ξ : ℂ))) z :=
    (differentiableAt_sqrtC hz').div_const _
  have p1 : DifferentiableAt ℂ (fun z => pθ1 z) z :=
    ((differentiable_fluxC z).mul_const _).div (differentiableAt_id.const_mul (2 : ℂ)) h2z
  have p2 : DifferentiableAt ℂ (fun z => pθ2 z ξ θ) z :=
    (((differentiableAt_amplitudeC hz').neg.mul_const _).mul_const _).const_mul _
  have p3 : DifferentiableAt ℂ (fun z => pθ3 z ξ θ) z :=
    ((da_w0C ξ θ hz').add ((da_w1C ξ θ hz').const_mul _)).const_mul _
  have p4 : DifferentiableAt ℂ (fun z => pθ4 z ξ θ) z :=
    (((da_w0D ξ θ hz').mul hs).add (((da_w1D ξ θ hz').mul hs).const_mul _)).const_mul _
  exact ((p1.add p2).add (p3.add p4)).differentiableWithinAt

/-- **Statement 3 (ξ).** z ↦ ∂_ξ is holomorphic on Re z > 0. -/
theorem differentiableOn_d01ξ (ξ θ : ℝ) :
    DifferentiableOn ℂ (fun z => d01ξ z ξ θ) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have hy := da_y01 ξ θ hz'
  have p1 : DifferentiableAt ℂ (fun z => pξ1 z ξ θ) z :=
    (((differentiableAt_amplitudeC hz').neg.mul_const _).mul_const _).const_mul _
  have p2 : DifferentiableAt ℂ (fun z => pξ2 z ξ θ) z :=
    (((da_w0D ξ θ hz').mul (hy.div_const 2)).add (((da_w1C ξ θ hz').const_mul _).add
      (((da_w1D ξ θ hz').mul (hy.div_const 2)).const_mul _))).const_mul _
  exact (p1.add p2).differentiableWithinAt

/-! ## 6. The disc, the flux words, the atoms -/

/-- The six flux words of the spline file (columns 0, powers 0–5): sign digit, exponent, numerator. A data fact;
the kernel never reads the string. Checked by the `#guard` below. -/
def FluxWords : Prop :=
  digit splineWords 0 = 1 ∧ readHex splineWords 1 3 = 58 ∧ readHex splineWords 4 16 = 9509352328556625717 ∧
  digit splineWords 21 = 1 ∧ readHex splineWords 22 3 = 63 ∧
    readHex splineWords 25 16 = 7914259595093784681 ∧
  digit splineWords 42 = 0 ∧ readHex splineWords 43 3 = 71 ∧
    readHex splineWords 46 16 = 13682119326671418801 ∧
  digit splineWords 63 = 1 ∧ readHex splineWords 64 3 = 71 ∧
    readHex splineWords 67 16 = 244963472104332103 ∧
  digit splineWords 84 = 0 ∧ readHex splineWords 85 3 = 75 ∧ readHex splineWords 88 16 = 89586751592837709 ∧
  digit splineWords 105 = 0 ∧ readHex splineWords 106 3 = 67 ∧
    readHex splineWords 109 16 = 4586090868385185

-- `FluxWords` holds for the pinned file (compiled evaluation at elaboration; the kernel never reads the string).
#guard digit splineWords 0 == 1 && readHex splineWords 1 3 == 58 &&
  readHex splineWords 4 16 == 9509352328556625717 &&
  digit splineWords 21 == 1 && readHex splineWords 22 3 == 63 &&
  readHex splineWords 25 16 == 7914259595093784681 &&
  digit splineWords 42 == 0 && readHex splineWords 43 3 == 71 &&
  readHex splineWords 46 16 == 13682119326671418801 &&
  digit splineWords 63 == 1 && readHex splineWords 64 3 == 71 &&
  readHex splineWords 67 16 == 244963472104332103 &&
  digit splineWords 84 == 0 && readHex splineWords 85 3 == 75 &&
  readHex splineWords 88 16 == 89586751592837709 &&
  digit splineWords 105 == 0 && readHex splineWords 106 3 == 67 &&
  readHex splineWords 109 16 == 4586090868385185

lemma dyadic_flux01 (h : FluxWords) :
    dyadic splineWords 0 = -((9509352328556625717 : ℝ) / 2 ^ 58) ∧
    dyadic splineWords 1 = -((7914259595093784681 : ℝ) / 2 ^ 63) ∧
    dyadic splineWords 2 = (13682119326671418801 : ℝ) / 2 ^ 71 ∧
    dyadic splineWords 3 = -((244963472104332103 : ℝ) / 2 ^ 71) ∧
    dyadic splineWords 4 = (89586751592837709 : ℝ) / 2 ^ 75 ∧
    dyadic splineWords 5 = (4586090868385185 : ℝ) / 2 ^ 67 := by
  obtain ⟨a0, b0, c0, a1, b1, c1, a2, b2, c2, a3, b3, c3, a4, b4, c4, a5, b5, c5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [dyadic] <;>
    norm_num [a0, b0, c0, a1, b1, c1, a2, b2, c2, a3, b3, c3, a4, b4, c4, a5, b5, c5]

lemma center_bounds01 : (23.46 : ℝ) ≤ center ∧ center ≤ 23.47 := by
  constructor <;> norm_num [center]

lemma disc01 {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) :
    21.96 ≤ z.re ∧ 21.96 ≤ ‖z‖ ∧ ‖z‖ ≤ 25 := by
  obtain ⟨hc1, hc2⟩ := center_bounds01
  have hre := re_pos_of_mem_closedBall hz
  have hd : ‖z - (center : ℂ)‖ ≤ 3 / 2 := by rw [← dist_eq_norm]; exact hz
  have hn : ‖z‖ ≤ ‖z - (center : ℂ)‖ + center := by
    calc ‖z‖ = ‖(z - (center : ℂ)) + (center : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - (center : ℂ)‖ + ‖(center : ℂ)‖ := norm_add_le _ _
      _ = ‖z - (center : ℂ)‖ + center := by rw [Complex.norm_of_nonneg (by linarith)]
  exact ⟨by linarith, by linarith [Complex.re_le_norm z], by linarith⟩

lemma sqrt01 {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) :
    ‖sqrtC z‖ ^ 2 = ‖z‖ ∧ 4.68 ≤ ‖sqrtC z‖ ∧ ‖sqrtC z‖ ≤ 5 := by
  have h2 : ‖sqrtC z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, sqrtC_sq]
  obtain ⟨-, hn1, hn2⟩ := disc01 hz
  have h0 := norm_nonneg (sqrtC z)
  exact ⟨h2, by nlinarith, by nlinarith⟩

/-- |F| ≤ 35 on the disc |z − λ_c| ≤ 3/2 (Σ|c_k|(3/2)^k = 34.29…). -/
lemma norm_flux01 (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) : ‖fluxC z‖ ≤ 35 := by
  have hd : ‖z - (center : ℂ)‖ ≤ 3 / 2 := by rw [← dist_eq_norm]; exact hz
  have key : ‖fluxC z‖ ≤ ∑ k ∈ Finset.range 6, |dyadic splineWords k| * (3 / 2) ^ k := by
    unfold fluxC seriesC
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Nat.mul_zero, Nat.zero_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd k) (abs_nonneg _)
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := dyadic_flux01 hW
  have e0 : |dyadic splineWords 0| ≤ 9509352328556625717 / 2 ^ 58 := by
    rw [d0, abs_neg, abs_of_pos (by norm_num)]
  have e1 : |dyadic splineWords 1| ≤ 7914259595093784681 / 2 ^ 63 := by
    rw [d1, abs_neg, abs_of_pos (by norm_num)]
  have e2 : |dyadic splineWords 2| ≤ 13682119326671418801 / 2 ^ 71 := by
    rw [d2, abs_of_pos (by norm_num)]
  have e3 : |dyadic splineWords 3| ≤ 244963472104332103 / 2 ^ 71 := by
    rw [d3, abs_neg, abs_of_pos (by norm_num)]
  have e4 : |dyadic splineWords 4| ≤ 89586751592837709 / 2 ^ 75 := by
    rw [d4, abs_of_pos (by norm_num)]
  have e5 : |dyadic splineWords 5| ≤ 4586090868385185 / 2 ^ 67 := by
    rw [d5, abs_of_pos (by norm_num)]
  refine key.trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith

lemma two_div_sqrt_pi01 : 2 / √π ≤ 1.1287 := by
  have h : (1.772 : ℝ) ≤ √π := (Real.le_sqrt' (by norm_num)).2 (by linarith [Real.pi_gt_d2])
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma sqrt_pi2_le01 : √(π / 2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith [Real.pi_le_four])
lemma sqrt_pi_le01 : √π ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith [Real.pi_le_four])
lemma sqrt2_le01 : √(2 : ℝ) ≤ 1.5 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

lemma norm_amp01 (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) :
    ‖amplitudeC z‖ ≤ 1 := by
  obtain ⟨-, hn1, -⟩ := disc01 hz
  obtain ⟨-, hs1, -⟩ := sqrt01 hz
  have hF := norm_flux01 hW hz
  unfold amplitudeC
  simp only [norm_div, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos pi_pos]
  have hpos : 0 < 4 * π * ‖z‖ * ‖sqrtC z‖ :=
    mul_pos (mul_pos (mul_pos (by norm_num) pi_pos) (by linarith)) (by linarith)
  rw [div_le_one hpos]
  have h1 : ‖fluxC z‖ ^ 2 ≤ 35 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF 2
  have h2 : (4 : ℝ) * 3.14 * 21.96 * 4.68 ≤ 4 * π * ‖z‖ * ‖sqrtC z‖ := by
    have hp := Real.pi_gt_d2.le
    gcongr
  linarith

/-- The sector of the exterior arguments on the disc: Re z ≥ (4/5)|z|. -/
lemma sector_y01 {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) (r : ℝ) :
    (4 / 5) * ‖sqrtC z * (r : ℂ)‖ ^ 2 ≤ ((sqrtC z * (r : ℂ)) ^ 2).re := by
  obtain ⟨hre, hn1, hn2⟩ := disc01 hz
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hn1; linarith
  rw [re_sq_sqrtC_mul z hz0 r]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma y01_eq (z : ℂ) (ξ θ : ℝ) : y01 z ξ θ = sqrtC z * ((θ / (2 * t01 ξ) : ℝ) : ℂ) := by
  unfold y01; push_cast; ring

lemma y2_eq01 (z : ℂ) (ξ θ : ℝ) :
    (√2 : ℂ) * y01 z ξ θ = sqrtC z * ((√2 * (θ / (2 * t01 ξ)) : ℝ) : ℂ) := by
  rw [y01_eq]; push_cast; ring

lemma sec_y01 {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) (ξ θ : ℝ) :
    (4 / 5) * ‖y01 z ξ θ‖ ^ 2 ≤ ((y01 z ξ θ) ^ 2).re := by
  rw [y01_eq]; exact sector_y01 hz _

lemma sec_y201 {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) (ξ θ : ℝ) :
    (4 / 5) * ‖(√2 : ℂ) * y01 z ξ θ‖ ^ 2 ≤ (((√2 : ℂ) * y01 z ξ θ) ^ 2).re := by
  rw [y2_eq01]; exact sector_y01 hz _

lemma norm_y_le_y201 (y : ℂ) : ‖y‖ ≤ ‖(√2 : ℂ) * y‖ := by
  rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have : (1 : ℝ) ≤ √2 := (Real.le_sqrt' one_pos).2 (by norm_num)
  exact le_mul_of_one_le_left (norm_nonneg _) this

lemma xexp01 {x u : ℝ} (_hx : 0 ≤ x) (h : (4 / 5) * x ^ 2 ≤ u) :
    x * Real.exp (-u) ≤ 1 ∧ x ^ 2 * Real.exp (-u) ≤ 2 := by
  have hu : 0 ≤ u := le_trans (by positivity) h
  have hq := Real.quadratic_le_exp_of_nonneg hu
  have hpos := Real.exp_pos u
  refine ⟨?_, ?_⟩
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith [sq_nonneg (x - 1), sq_nonneg u]
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith [sq_nonneg u]

lemma inv_sqrt45_01 : 1 / √(4 / 5 : ℝ) ≤ 2 := by
  have h : (1 / 2 : ℝ) ≤ √(4 / 5) := (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The atoms at a point of the sector (4/5)|w|² ≤ Re w². -/
lemma sector01 {w : ℂ} (hw : (4 / 5) * ‖w‖ ^ 2 ≤ (w ^ 2).re) :
    ‖Complex.exp (-(w ^ 2))‖ ≤ 1 ∧ ‖w‖ * ‖Complex.exp (-(w ^ 2))‖ ≤ 1 ∧
    ‖w‖ ^ 2 * ‖Complex.exp (-(w ^ 2))‖ ≤ 2 ∧ ‖erfC w‖ ≤ 2 ∧ ‖erfcC w‖ ≤ 3 ∧
    ‖erfD w‖ ≤ 1.1287 ∧ ‖w‖ * ‖erfD w‖ ≤ 1.1287 := by
  have hn : ‖Complex.exp (-(w ^ 2))‖ = Real.exp (-(w ^ 2).re) := by
    rw [Complex.norm_exp, Complex.neg_re]
  have hu : 0 ≤ (w ^ 2).re := le_trans (by positivity) hw
  have hg1 : ‖Complex.exp (-(w ^ 2))‖ ≤ 1 := by
    rw [hn]; exact Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨h1, h2⟩ := xexp01 (norm_nonneg w) hw
  rw [← hn] at h1 h2
  have her : ‖erfC w‖ ≤ 2 := (norm_erfC_le_of_re w (by norm_num) hw).trans inv_sqrt45_01
  have herc : ‖erfcC w‖ ≤ 3 := by
    unfold erfcC
    calc ‖1 - erfC w‖ ≤ ‖(1 : ℂ)‖ + ‖erfC w‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [norm_one]; linarith
  have hD : ‖erfD w‖ = 2 / √π * ‖Complex.exp (-(w ^ 2))‖ := by
    unfold erfD; rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
  have hc := two_div_sqrt_pi01
  refine ⟨hg1, h1, h2, her, herc, ?_, ?_⟩
  · rw [hD]
    calc 2 / √π * ‖Complex.exp (-(w ^ 2))‖ ≤ 1.1287 * 1 :=
          mul_le_mul hc hg1 (norm_nonneg _) (by norm_num)
      _ = 1.1287 := by norm_num
  · rw [hD]
    calc ‖w‖ * (2 / √π * ‖Complex.exp (-(w ^ 2))‖) = 2 / √π * (‖w‖ * ‖Complex.exp (-(w ^ 2))‖) := by ring
      _ ≤ 1.1287 * 1 := mul_le_mul hc h1 (by positivity) (by norm_num)
      _ = 1.1287 := by norm_num

lemma t01_facts {ξ : ℝ} (hξ : Real.log 179000 ≤ ξ) :
    0 < t01 ξ ∧ t01 ξ ^ 2 = Real.exp (-ξ) ∧ Real.exp (-ξ) ≤ 1 / 179000 ∧ t01 ξ ≤ 0.00237 ∧ t01 ξ ≤ 1 := by
  have h0 : 0 < t01 ξ := t01_pos ξ
  have h2 : t01 ξ ^ 2 = Real.exp (-ξ) := by
    unfold t01; rw [sq, ← Real.exp_add]; congr 1; ring
  have he : Real.exp (-ξ) ≤ 1 / 179000 := by
    have e : Real.exp (-Real.log 179000) = 1 / 179000 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [← e]; exact Real.exp_le_exp.2 (by linarith)
  have ht : t01 ξ ≤ 0.00237 := by nlinarith
  exact ⟨h0, h2, he, ht, by linarith⟩

/-! ## 7. Bounds on the pieces -/

lemma norm_w0C01 (z y : ℂ) (hF : ‖fluxC z‖ ≤ 35) (hz : 21.96 ≤ ‖z‖) (he : ‖erfcC y‖ ≤ 3) :
    ‖w0C z y‖ ≤ 2.5 := by
  unfold w0C
  simp only [norm_div, norm_mul, norm_neg, Complex.norm_two]
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul hF he (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 35)
  linarith

lemma norm_w1C01 (z y : ℂ) (hA : ‖amplitudeC z‖ ≤ 1) (he2 : ‖erfcC ((√2 : ℂ) * y)‖ ≤ 3)
    (hg : ‖Complex.exp (-(y ^ 2))‖ ≤ 1) (her : ‖erfC y‖ ≤ 2) : ‖w1C z y‖ ≤ 8 := by
  have c1 : ‖(√(π / 2) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]; exact sqrt_pi2_le01
  have c4 : ‖(√π : ℂ) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_two]
    linarith [sqrt_pi_le01]
  have hX : ‖(√(π / 2) : ℂ) * erfcC ((√2 : ℂ) * y)‖ ≤ 2 * 3 := by
    rw [norm_mul]; exact mul_le_mul c1 he2 (norm_nonneg _) (by norm_num)
  have hY : ‖(√π : ℂ) / 2 * Complex.exp (-(y ^ 2)) * erfC y‖ ≤ 1 * 1 * 2 := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul c4 hg (norm_nonneg _) (by norm_num)) her (norm_nonneg _) (by norm_num)
  unfold w1C
  rw [norm_mul]
  calc _ ≤ 1 * (2 * 3 + 1 * 1 * 2) :=
        mul_le_mul hA ((norm_add_le _ _).trans (add_le_add hX hY)) (norm_nonneg _) zero_le_one
    _ = 8 := by norm_num

lemma norm_h1C01 (z : ℂ) (θ : ℝ) (hA : ‖amplitudeC z‖ ≤ 1) : ‖h1C z θ‖ ≤ 2 := by
  have c1 : ‖(√(π / 2) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]; exact sqrt_pi2_le01
  have hcos : ‖((Real.cos (θ / 2) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_cos_le_one _
  unfold h1C
  rw [norm_mul, norm_mul, norm_neg]
  calc _ ≤ 1 * 2 * 1 := mul_le_mul (mul_le_mul hA c1 (norm_nonneg _) zero_le_one) hcos (norm_nonneg _)
        (by norm_num)
    _ = 2 := by norm_num

lemma norm_w0D_s01 (z y : ℂ) (hF : ‖fluxC z‖ ≤ 35) (hs1 : 4.68 ≤ ‖sqrtC z‖) (hs2 : ‖sqrtC z‖ ^ 2 = ‖z‖)
    (hE : ‖erfD y‖ ≤ 1.1287) : ‖w0D z y‖ * ‖sqrtC z‖ ≤ 4.222 := by
  unfold w0D
  simp only [norm_div, norm_mul, Complex.norm_two]
  rw [← hs2]
  have hp : 0 < ‖sqrtC z‖ := by linarith
  have h1 : ‖fluxC z‖ * ‖erfD y‖ ≤ 35 * 1.1287 := mul_le_mul hF hE (norm_nonneg _) (by norm_num)
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos two_pos (pow_pos hp 2))]
  linarith [mul_le_mul_of_nonneg_right h1 hp.le, mul_le_mul_of_nonneg_right hs1 hp.le]

lemma norm_w0D_y01 (z y : ℂ) (hF : ‖fluxC z‖ ≤ 35) (hz : 21.96 ≤ ‖z‖) (hEy : ‖y‖ * ‖erfD y‖ ≤ 1.1287) :
    ‖w0D z y‖ * ‖y‖ ≤ 1 := by
  unfold w0D
  simp only [norm_div, norm_mul, Complex.norm_two]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have := mul_le_mul hF hEy (by positivity) (by norm_num : (0 : ℝ) ≤ 35)
  linarith

lemma norm_w1D_le01 (z y : ℂ) : ‖w1D z y‖ ≤ ‖amplitudeC z‖ * (3 * ‖erfD ((√2 : ℂ) * y)‖ +
    2 * (‖y‖ * ‖Complex.exp (-(y ^ 2))‖) * ‖erfC y‖ + ‖Complex.exp (-(y ^ 2))‖ * ‖erfD y‖) := by
  have c1 : ‖(√(π / 2) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]; exact sqrt_pi2_le01
  have c2 : ‖(√2 : ℂ)‖ ≤ 1.5 := by
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]; exact sqrt2_le01
  have c3 : ‖(√π : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]; exact sqrt_pi_le01
  have c4 : ‖(√π : ℂ) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_two]
    linarith [sqrt_pi_le01]
  unfold w1D
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  simp only [norm_neg, norm_mul]
  have t1 : ‖(√(π / 2) : ℂ)‖ * ‖(√2 : ℂ)‖ * ‖erfD ((√2 : ℂ) * y)‖ ≤ 3 * ‖erfD ((√2 : ℂ) * y)‖ := by
    have : ‖(√(π / 2) : ℂ)‖ * ‖(√2 : ℂ)‖ ≤ 3 := by
      calc _ ≤ 2 * 1.5 := mul_le_mul c1 c2 (norm_nonneg _) (by norm_num)
        _ = 3 := by norm_num
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have t2 : ‖(√π : ℂ)‖ * ‖y‖ * ‖Complex.exp (-(y ^ 2))‖ * ‖erfC y‖ ≤
      2 * (‖y‖ * ‖Complex.exp (-(y ^ 2))‖) * ‖erfC y‖ := by
    have := mul_le_mul_of_nonneg_right c3
      (by positivity : (0 : ℝ) ≤ ‖y‖ * ‖Complex.exp (-(y ^ 2))‖ * ‖erfC y‖)
    linarith
  have t3 : ‖(√π : ℂ) / 2‖ * ‖Complex.exp (-(y ^ 2))‖ * ‖erfD y‖ ≤
      ‖Complex.exp (-(y ^ 2))‖ * ‖erfD y‖ := by
    have := mul_le_mul_of_nonneg_right c4
      (by positivity : (0 : ℝ) ≤ ‖Complex.exp (-(y ^ 2))‖ * ‖erfD y‖)
    linarith
  linarith

lemma w1D_bounds01 (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) (ξ θ : ℝ) :
    ‖w1D z (y01 z ξ θ)‖ ≤ 9 ∧ ‖w1D z (y01 z ξ θ)‖ * ‖y01 z ξ θ‖ ≤ 13 := by
  obtain ⟨g1, yg, y2g, er, -, E, yE⟩ := sector01 (sec_y01 hz ξ θ)
  obtain ⟨-, -, -, -, -, E2, y2E2⟩ := sector01 (sec_y201 hz ξ θ)
  have hyy := norm_y_le_y201 (y01 z ξ θ)
  have hA := norm_amp01 hW hz
  have hle := norm_w1D_le01 z (y01 z ξ θ)
  have hI0 : 0 ≤ 3 * ‖erfD ((√2 : ℂ) * y01 z ξ θ)‖ +
      2 * (‖y01 z ξ θ‖ * ‖Complex.exp (-(y01 z ξ θ ^ 2))‖) * ‖erfC (y01 z ξ θ)‖ +
      ‖Complex.exp (-(y01 z ξ θ ^ 2))‖ * ‖erfD (y01 z ξ θ)‖ := by positivity
  have i1 : (‖y01 z ξ θ‖ * ‖Complex.exp (-(y01 z ξ θ ^ 2))‖) * ‖erfC (y01 z ξ θ)‖ ≤ 1 * 2 :=
    mul_le_mul yg er (norm_nonneg _) zero_le_one
  have i2 : ‖Complex.exp (-(y01 z ξ θ ^ 2))‖ * ‖erfD (y01 z ξ θ)‖ ≤ 1 * 1.1287 :=
    mul_le_mul g1 E (norm_nonneg _) zero_le_one
  have hI : 3 * ‖erfD ((√2 : ℂ) * y01 z ξ θ)‖ +
      2 * (‖y01 z ξ θ‖ * ‖Complex.exp (-(y01 z ξ θ ^ 2))‖) * ‖erfC (y01 z ξ θ)‖ +
      ‖Complex.exp (-(y01 z ξ θ ^ 2))‖ * ‖erfD (y01 z ξ θ)‖ ≤ 8.52 := by linarith
  have j1 : ‖erfD ((√2 : ℂ) * y01 z ξ θ)‖ * ‖y01 z ξ θ‖ ≤ 1.1287 := by
    have := mul_le_mul_of_nonneg_left hyy (norm_nonneg (erfD ((√2 : ℂ) * y01 z ξ θ)))
    linarith
  have j2 : (‖y01 z ξ θ‖ ^ 2 * ‖Complex.exp (-(y01 z ξ θ ^ 2))‖) * ‖erfC (y01 z ξ θ)‖ ≤ 2 * 2 :=
    mul_le_mul y2g er (norm_nonneg _) (by norm_num)
  have j3 : ‖Complex.exp (-(y01 z ξ θ ^ 2))‖ * (‖y01 z ξ θ‖ * ‖erfD (y01 z ξ θ)‖) ≤ 1 * 1.1287 :=
    mul_le_mul g1 yE (by positivity) zero_le_one
  have hIy : (3 * ‖erfD ((√2 : ℂ) * y01 z ξ θ)‖ +
      2 * (‖y01 z ξ θ‖ * ‖Complex.exp (-(y01 z ξ θ ^ 2))‖) * ‖erfC (y01 z ξ θ)‖ +
      ‖Complex.exp (-(y01 z ξ θ ^ 2))‖ * ‖erfD (y01 z ξ θ)‖) * ‖y01 z ξ θ‖ ≤ 13 := by
    linarith
  refine ⟨?_, ?_⟩
  · have := mul_le_mul hA hI hI0 zero_le_one
    linarith
  · have a := mul_le_mul_of_nonneg_right hle (norm_nonneg (y01 z ξ θ))
    have b := mul_le_mul_of_nonneg_right hA (mul_nonneg hI0 (norm_nonneg (y01 z ξ θ)))
    linarith

lemma b_pθ1 (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) : ‖pθ1 z‖ ≤ 1 := by
  have hF := norm_flux01 hW hz
  obtain ⟨-, hn, -⟩ := disc01 hz
  unfold pθ1
  simp only [norm_div, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / π), div_le_iff₀ (by linarith)]
  have hpi : 1 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
  have := mul_le_mul hF hpi (by positivity) (by norm_num : (0 : ℝ) ≤ 35)
  linarith

lemma b_pθ2 (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) {ξ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) (θ : ℝ) : ‖pθ2 z ξ θ‖ ≤ 2 := by
  obtain ⟨h0, -, -, -, ht1⟩ := t01_facts hξ
  have hA := norm_amp01 hW hz
  have c1 : ‖(√(π / 2) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]; exact sqrt_pi2_le01
  have hr : ‖(((-(Real.sin (θ / 2) / 2)) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := Real.neg_one_le_sin (θ / 2)
    have := Real.sin_le_one (θ / 2)
    constructor <;> linarith
  unfold pθ2
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_of_nonneg h0.le]
  calc _ ≤ 1 * (1 * 2 * 1) :=
        mul_le_mul ht1 (mul_le_mul (mul_le_mul hA c1 (norm_nonneg _) zero_le_one) hr (norm_nonneg _)
          (by norm_num)) (by positivity) zero_le_one
    _ = 2 := by norm_num

lemma b_pθ3 (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) {ξ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) (θ : ℝ) : ‖pθ3 z ξ θ‖ ≤ 32 := by
  obtain ⟨h0, -, -, -, ht1⟩ := t01_facts hξ
  obtain ⟨g1, -, -, er, erc, -, -⟩ := sector01 (sec_y01 hz ξ θ)
  obtain ⟨-, -, -, -, erc2, -, -⟩ := sector01 (sec_y201 hz ξ θ)
  have hF := norm_flux01 hW hz
  have hA := norm_amp01 hW hz
  have hn := (disc01 hz).2.1
  have w0 := norm_w0C01 z _ hF hn erc
  have w1 := norm_w1C01 z _ hA erc2 g1 er
  have hc := norm_cutD01 θ
  have inner : ‖w0C z (y01 z ξ θ) + (t01 ξ : ℂ) * w1C z (y01 z ξ θ)‖ ≤ 2.5 + 1 * 8 := by
    refine (norm_add_le _ _).trans (add_le_add w0 ?_)
    rw [norm_mul, Complex.norm_of_nonneg h0.le]
    exact mul_le_mul ht1 w1 (norm_nonneg _) zero_le_one
  unfold pθ3
  rw [norm_mul]
  calc _ ≤ 3 * (2.5 + 1 * 8) := mul_le_mul hc inner (norm_nonneg _) (by norm_num)
    _ ≤ 32 := by norm_num

lemma real_p4_01 {t P X W S : ℝ} (h0 : 0 < t)
    (hn : P ≤ X * (S / (2 * t)) + t * (W * (S / (2 * t)))) (hX : X * S ≤ 4.222) (hWS : W * S ≤ 45) :
    t * P ≤ 2.111 + 22.5 * t := by
  have e : t * (S / (2 * t)) = S / 2 := by
    rw [mul_div_assoc', mul_comm t S, mul_div_mul_right _ _ h0.ne']
  have c := mul_le_mul_of_nonneg_left hWS h0.le
  calc t * P ≤ t * (X * (S / (2 * t)) + t * (W * (S / (2 * t)))) := mul_le_mul_of_nonneg_left hn h0.le
    _ = X * (t * (S / (2 * t))) + t * (W * (t * (S / (2 * t)))) := by ring
    _ = X * (S / 2) + t * (W * (S / 2)) := by rw [e]
    _ ≤ 2.111 + 22.5 * t := by linarith

lemma b_pθ4 (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) {ξ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) (θ : ℝ) : t01 ξ * ‖pθ4 z ξ θ‖ ≤ 2.111 + 22.5 * t01 ξ := by
  obtain ⟨h0, -, -, -, -⟩ := t01_facts hξ
  obtain ⟨-, -, -, -, -, E, -⟩ := sector01 (sec_y01 hz ξ θ)
  obtain ⟨hs2, hs1, hs5⟩ := sqrt01 hz
  have hF := norm_flux01 hW hz
  have a := norm_w0D_s01 z (y01 z ξ θ) hF hs1 hs2 E
  have b := (w1D_bounds01 hW hz ξ θ).1
  have c : ‖w1D z (y01 z ξ θ)‖ * ‖sqrtC z‖ ≤ 45 := by
    have := mul_le_mul b hs5 (norm_nonneg _) (by norm_num)
    linarith
  have ha : ‖sqrtC z / (2 * (t01 ξ : ℂ))‖ = ‖sqrtC z‖ / (2 * t01 ξ) := by
    rw [norm_div, norm_mul, Complex.norm_two, Complex.norm_of_nonneg h0.le]
  have hn : ‖pθ4 z ξ θ‖ ≤ ‖w0D z (y01 z ξ θ)‖ * (‖sqrtC z‖ / (2 * t01 ξ)) +
      t01 ξ * (‖w1D z (y01 z ξ θ)‖ * (‖sqrtC z‖ / (2 * t01 ξ))) := by
    unfold pθ4
    rw [norm_mul]
    refine (mul_le_mul (norm_cut01 θ) (norm_add_le _ _) (norm_nonneg _) zero_le_one).trans (le_of_eq ?_)
    rw [one_mul, norm_mul, norm_mul, norm_mul, ha, Complex.norm_of_nonneg h0.le]
  exact real_p4_01 h0 hn a c

lemma norm_d01ξ_le (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) {ξ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) (θ : ℝ) : ‖d01ξ z ξ θ‖ ≤ 12 := by
  obtain ⟨h0, -, -, -, ht1⟩ := t01_facts hξ
  obtain ⟨g1, -, -, er, -, -, yE⟩ := sector01 (sec_y01 hz ξ θ)
  obtain ⟨-, -, -, -, erc2, -, -⟩ := sector01 (sec_y201 hz ξ θ)
  have hF := norm_flux01 hW hz
  have hA := norm_amp01 hW hz
  have hn := (disc01 hz).2.1
  have w1 := norm_w1C01 z _ hA erc2 g1 er
  have w0y := norm_w0D_y01 z (y01 z ξ θ) hF hn yE
  have w1y := (w1D_bounds01 hW hz ξ θ).2
  have hc : ‖(((-(t01 ξ) / 2 : ℝ)) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hy2 : ‖y01 z ξ θ / 2‖ = ‖y01 z ξ θ‖ / 2 := by rw [norm_div, Complex.norm_two]
  have p1 : ‖pξ1 z ξ θ‖ ≤ 1 := by
    unfold pξ1
    rw [norm_mul]
    calc _ ≤ (1 / 2) * 2 := mul_le_mul hc (norm_h1C01 z θ hA) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have e1 : ‖w0D z (y01 z ξ θ) * (y01 z ξ θ / 2)‖ ≤ 1 / 2 := by
    rw [norm_mul, hy2]; linarith
  have e2 : ‖((-(t01 ξ) / 2 : ℝ) : ℂ) * w1C z (y01 z ξ θ)‖ ≤ 4 := by
    rw [norm_mul]
    calc _ ≤ 1 / 2 * 8 := mul_le_mul hc w1 (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have e3 : ‖(t01 ξ : ℂ) * (w1D z (y01 z ξ θ) * (y01 z ξ θ / 2))‖ ≤ 6.5 := by
    rw [norm_mul, norm_mul, hy2, Complex.norm_of_nonneg h0.le]
    have := mul_le_mul ht1 w1y (by positivity) (by norm_num)
    linarith
  have p2 : ‖pξ2 z ξ θ‖ ≤ 11 := by
    unfold pξ2
    rw [norm_mul]
    have inner := (norm_add_le _ _).trans (add_le_add e1 ((norm_add_le _ _).trans (add_le_add e2 e3)))
    calc _ ≤ 1 * (1 / 2 + (4 + 6.5)) := mul_le_mul (norm_cut01 θ) inner (norm_nonneg _) zero_le_one
      _ ≤ 11 := by norm_num
  unfold d01ξ
  calc _ ≤ ‖pξ1 z ξ θ‖ + ‖pξ2 z ξ θ‖ := norm_add_le _ _
    _ ≤ 12 := by linarith

/-! ## 8. The velocity bound (statement 4) -/

theorem bound01_θ (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) {ξ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) (θ : ℝ) : Real.exp (-ξ) * ‖d01θ z ξ θ‖ ≤ 0.0055 := by
  obtain ⟨h0, h2, he, ht, -⟩ := t01_facts hξ
  have b1 := b_pθ1 hW hz
  have b2 := b_pθ2 hW hz hξ θ
  have b3 := b_pθ3 hW hz hξ θ
  have b4 := b_pθ4 hW hz hξ θ
  have hd : ‖d01θ z ξ θ‖ ≤ ‖pθ1 z‖ + ‖pθ2 z ξ θ‖ + (‖pθ3 z ξ θ‖ + ‖pθ4 z ξ θ‖) := by
    unfold d01θ
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  have hE : t01 ξ ^ 2 ≤ 1 / 179000 := by rw [h2]; exact he
  rw [← h2]
  have hA : t01 ξ ^ 2 * ‖d01θ z ξ θ‖ ≤
      t01 ξ ^ 2 * (‖pθ1 z‖ + ‖pθ2 z ξ θ‖ + (‖pθ3 z ξ θ‖ + ‖pθ4 z ξ θ‖)) :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have hB : t01 ξ ^ 2 * (‖pθ1 z‖ + ‖pθ2 z ξ θ‖ + ‖pθ3 z ξ θ‖) ≤ t01 ξ ^ 2 * 35 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hC : t01 ξ * (t01 ξ * ‖pθ4 z ξ θ‖) ≤ t01 ξ * (2.111 + 22.5 * t01 ξ) :=
    mul_le_mul_of_nonneg_left b4 h0.le
  linarith

theorem bound01_ξ (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) {ξ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) (θ : ℝ) : Real.exp (-ξ) * ‖d01ξ z ξ θ‖ ≤ 0.0005 := by
  obtain ⟨-, -, he, -, -⟩ := t01_facts hξ
  calc _ ≤ (1 / 179000) * 12 :=
        mul_le_mul he (norm_d01ξ_le hW hz hξ θ) (norm_nonneg _) (by norm_num)
    _ ≤ 0.0005 := by norm_num

lemma sqrt_sq_add_le01 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a ^ 2 + b ^ 2) ≤ a + b := by
  rw [Real.sqrt_le_left (add_nonneg ha hb)]
  nlinarith [mul_nonneg ha hb]

/-- **Statement 4.** The velocity (r⁻¹∂_θ, −∂_r) of orders 0 and 1, ∂_r = e^{−ξ}∂_ξ, r⁻¹ = e^{−ξ}, is at most
0.006 in Euclidean norm for |z − λ_c| ≤ 3/2, r ≥ 179000 and every θ. -/
theorem velocity01_le (hW : FluxWords) {z : ℂ} (hz : z ∈ closedBall (center : ℂ) (3 / 2)) {ξ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) (θ : ℝ) :
    Real.exp (-ξ) * Real.sqrt (‖d01θ z ξ θ‖ ^ 2 + ‖d01ξ z ξ θ‖ ^ 2) ≤ 0.006 := by
  have h1 := bound01_θ hW hz hξ θ
  have h2 := bound01_ξ hW hz hξ θ
  calc _ ≤ Real.exp (-ξ) * (‖d01θ z ξ θ‖ + ‖d01ξ z ξ θ‖) :=
        mul_le_mul_of_nonneg_left (sqrt_sq_add_le01 (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
    _ ≤ 0.006 := by linarith

/-! ## 9. The change over the small disc (statement 5) -/

lemma halfplane01 : closedBall (center : ℂ) (3 / 2) ⊆ {z : ℂ | 0 < z.re} := fun z hz => by
  have := (disc01 hz).1
  show 0 < z.re
  linarith

/-- **Statement 3 on the disc.** -/
theorem differentiableOn_d01_ball (ξ θ : ℝ) :
    DifferentiableOn ℂ (fun z => d01θ z ξ θ) (ball (center : ℂ) (3 / 2)) ∧
    DifferentiableOn ℂ (fun z => d01ξ z ξ θ) (ball (center : ℂ) (3 / 2)) :=
  ⟨(differentiableOn_d01θ ξ θ).mono (ball_subset_closedBall.trans halfplane01),
    (differentiableOn_d01ξ ξ θ).mono (ball_subset_closedBall.trans halfplane01)⟩

/-- Cauchy on discs of radius 1.46 about the points of |w − λ_c| ≤ .04, then the mean value inequality. -/
lemma change_of_bound01 {f : ℂ → ℂ} {M : ℝ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hM : ∀ z ∈ closedBall (center : ℂ) (3 / 2), ‖f z‖ ≤ M) {w : ℂ}
    (hw : w ∈ closedBall (center : ℂ) 0.04) : ‖f w - f center‖ ≤ M / 1.46 * ‖w - center‖ := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsmall : closedBall (center : ℂ) 0.04 ⊆ {z : ℂ | 0 < z.re} :=
    (closedBall_subset_closedBall (by norm_num)).trans halfplane01
  have hD : ∀ p ∈ closedBall (center : ℂ) 0.04, ‖deriv f p‖ ≤ M / 1.46 := by
    intro p hp
    have hb : closedBall p 1.46 ⊆ closedBall (center : ℂ) (3 / 2) := by
      apply closedBall_subset_closedBall'
      have : dist p (center : ℂ) ≤ 0.04 := hp
      linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) ?_ ?_
    · exact hf.diffContOnCl_ball (hb.trans halfplane01)
    · intro y hy; exact hM y (hb (sphere_subset_closedBall hy))
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hf x (hsmall hx)).differentiableAt (hopen.mem_nhds (hsmall hx))) hD
    (convex_closedBall _ _) (mem_closedBall_self (by norm_num)) hw

/-- **Statement 5.** For |w − λ_c| ≤ 0.04, r ≥ 179000 and every θ:
λ_c · e^{−ξ} · ‖(Δ∂_θ, Δ∂_ξ)‖₂ ≤ 0.1 |w − λ_c|. -/
theorem change01_le (hW : FluxWords) {w : ℂ} (hw : w ∈ closedBall (center : ℂ) 0.04) {ξ : ℝ}
    (hξ : Real.log 179000 ≤ ξ) (θ : ℝ) :
    center * Real.exp (-ξ) * Real.sqrt (‖d01θ w ξ θ - d01θ center ξ θ‖ ^ 2 +
      ‖d01ξ w ξ θ - d01ξ center ξ θ‖ ^ 2) ≤ 0.1 * ‖w - center‖ := by
  have he0 : 0 ≤ Real.exp (-ξ) := (Real.exp_pos _).le
  have hθ : ‖(Real.exp (-ξ) : ℂ) * d01θ w ξ θ - (Real.exp (-ξ) : ℂ) * d01θ center ξ θ‖ ≤
      0.0055 / 1.46 * ‖w - center‖ := by
    refine change_of_bound01 (f := fun z => (Real.exp (-ξ) : ℂ) * d01θ z ξ θ) ?_ ?_ hw
    · exact (differentiableOn_d01θ ξ θ).const_mul _
    · intro z hz
      show ‖(Real.exp (-ξ) : ℂ) * d01θ z ξ θ‖ ≤ 0.0055
      rw [norm_mul, Complex.norm_of_nonneg he0]; exact bound01_θ hW hz hξ θ
  have hξ' : ‖(Real.exp (-ξ) : ℂ) * d01ξ w ξ θ - (Real.exp (-ξ) : ℂ) * d01ξ center ξ θ‖ ≤
      0.0005 / 1.46 * ‖w - center‖ := by
    refine change_of_bound01 (f := fun z => (Real.exp (-ξ) : ℂ) * d01ξ z ξ θ) ?_ ?_ hw
    · exact (differentiableOn_d01ξ ξ θ).const_mul _
    · intro z hz
      show ‖(Real.exp (-ξ) : ℂ) * d01ξ z ξ θ‖ ≤ 0.0005
      rw [norm_mul, Complex.norm_of_nonneg he0]; exact bound01_ξ hW hz hξ θ
  rw [← mul_sub, norm_mul, Complex.norm_of_nonneg he0] at hθ hξ'
  obtain ⟨hc1, hc2⟩ := center_bounds01
  have hc0 : 0 ≤ center := by linarith
  have hwn := norm_nonneg (w - center)
  calc _ ≤ center * Real.exp (-ξ) * (‖d01θ w ξ θ - d01θ center ξ θ‖ + ‖d01ξ w ξ θ - d01ξ center ξ θ‖) :=
        mul_le_mul_of_nonneg_left (sqrt_sq_add_le01 (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hc0 he0)
    _ = center * (Real.exp (-ξ) * ‖d01θ w ξ θ - d01θ center ξ θ‖ +
          Real.exp (-ξ) * ‖d01ξ w ξ θ - d01ξ center ξ θ‖) := by ring
    _ ≤ 23.47 * ((0.0055 / 1.46 + 0.0005 / 1.46) * ‖w - center‖) :=
        mul_le_mul hc2 (by linarith) (by positivity) (by norm_num)
    _ ≤ 0.1 * ‖w - center‖ := by linarith

/-- Control: the flux constant 35 is not slack; Σ|c_k|(3/2)^k exceeds 34. -/
theorem ctrl_flux_sum_gt :
    (34 : ℝ) < 9509352328556625717 / 2 ^ 58 + 7914259595093784681 / 2 ^ 63 * (3 / 2) +
      13682119326671418801 / 2 ^ 71 * (3 / 2) ^ 2 + 244963472104332103 / 2 ^ 71 * (3 / 2) ^ 3 +
      89586751592837709 / 2 ^ 75 * (3 / 2) ^ 4 + 4586090868385185 / 2 ^ 67 * (3 / 2) ^ 5 := by
  norm_num

end Karman.BaseC

#print axioms Karman.BaseC.exteriorC_split
#print axioms Karman.BaseC.hasDerivAt_order01_θ
#print axioms Karman.BaseC.hasDerivAt_order01_ξ
#print axioms Karman.BaseC.differentiableOn_d01θ
#print axioms Karman.BaseC.differentiableOn_d01ξ
#print axioms Karman.BaseC.differentiableOn_d01_ball
#print axioms Karman.BaseC.velocity01_le
#print axioms Karman.BaseC.change01_le
