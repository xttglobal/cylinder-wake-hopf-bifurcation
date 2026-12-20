import Karman.BaseComplex

/-! # The complex error function is bounded on sectors

For the complex `matched_tame` behind `BaseHolo` (`notes/lean/base-complex-done.md`): the exterior profiles use
erfc(y) with y = √z θ/(2t), θ ≥ 0, t > 0, so arg y = arg √z is tiny on the frozen discs. From the definition
erfC w = (2/√π)·w·∫₀¹ e^{−(sw)²} ds and the Gaussian integral on [0, ∞):

  ‖erfC w‖ ≤ ‖w‖ / √(Re w²)      whenever Re w² > 0  (`norm_erfC_le`),

so on |arg w| ≤ φ < π/4, where Re w² ≥ cos(2φ)‖w‖², ‖erfC w‖ ≤ cos(2φ)^{−1/2} (`norm_erfC_le_of_re`).
No contour shift is needed.
-/

noncomputable section
namespace Karman.BaseC
open Real MeasureTheory Set

/-- ‖∫₀¹ e^{−(sw)²} ds‖ ≤ ∫₀^∞ e^{−Re(w²) s²} ds = √(π/Re w²)/2. -/
theorem norm_integral_gauss_le (w : ℂ) (hw : 0 < (w ^ 2).re) :
    ‖∫ s in (0 : ℝ)..1, Complex.exp (-(((s : ℂ) * w) ^ 2))‖ ≤ √(π / (w ^ 2).re) / 2 := by
  set c := (w ^ 2).re with hc
  have hpt : ∀ s : ℝ, ‖Complex.exp (-(((s : ℂ) * w) ^ 2))‖ = Real.exp (-c * s ^ 2) := by
    intro s
    rw [Complex.norm_exp]
    congr 1
    rw [mul_pow, Complex.neg_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hc]
    ring
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-c * s ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq hw).integrableOn
  calc ‖∫ s in (0 : ℝ)..1, Complex.exp (-(((s : ℂ) * w) ^ 2))‖
      ≤ ∫ s in (0 : ℝ)..1, ‖Complex.exp (-(((s : ℂ) * w) ^ 2))‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ s in Ioc (0 : ℝ) 1, Real.exp (-c * s ^ 2) := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ => hpt s
    _ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-c * s ^ 2) :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
    _ = √(π / c) / 2 := integral_gaussian_Ioi c

/-- **‖erfC w‖ ≤ ‖w‖/√(Re w²)** when Re w² > 0. -/
theorem norm_erfC_le (w : ℂ) (hw : 0 < (w ^ 2).re) : ‖erfC w‖ ≤ ‖w‖ / √((w ^ 2).re) := by
  set c := (w ^ 2).re with hc
  have hc0 : 0 < √c := Real.sqrt_pos.2 hw
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : ‖((2 / √π : ℝ) : ℂ)‖ = 2 / √π := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [erfC, norm_mul, norm_mul, h2]
  calc 2 / √π * ‖w‖ * ‖∫ s in (0 : ℝ)..1, Complex.exp (-(((s : ℂ) * w) ^ 2))‖
      ≤ 2 / √π * ‖w‖ * (√(π / c) / 2) :=
        mul_le_mul_of_nonneg_left (norm_integral_gauss_le w hw) (by positivity)
    _ = ‖w‖ / √c := by
        rw [Real.sqrt_div' π hw.le]
        field_simp

/-- On a sector: if Re w² ≥ a‖w‖² with a > 0, then ‖erfC w‖ ≤ a^{−1/2}. -/
theorem norm_erfC_le_of_re (w : ℂ) {a : ℝ} (ha : 0 < a) (hre : a * ‖w‖ ^ 2 ≤ (w ^ 2).re) :
    ‖erfC w‖ ≤ 1 / √a := by
  by_cases hw : w = 0
  · subst hw
    simp [erfC]
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hpos : 0 < (w ^ 2).re := lt_of_lt_of_le (by positivity) hre
  refine (norm_erfC_le w hpos).trans ?_
  have hsa : √a * ‖w‖ ≤ √((w ^ 2).re) := by
    rw [← Real.sqrt_sq hn.le, ← Real.sqrt_mul ha.le]
    exact Real.sqrt_le_sqrt hre
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hpos) hs, one_mul, mul_comm]
  exact hsa

/-- (√z)² = z for the principal root `sqrtC`. -/
theorem sqrtC_sq (z : ℂ) : sqrtC z ^ 2 = z := by
  unfold sqrtC
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow z two_ne_zero

/-- **The sector constant on the frozen discs.** For y = √z·r with r real, Re y² = (Re z/‖z‖)·‖y‖²: the exterior
arguments y = √z θ/(2t) lie in the sector with a = Re z/‖z‖, with no estimate on arg √z. -/
theorem re_sq_sqrtC_mul (z : ℂ) (hz : z ≠ 0) (r : ℝ) :
    ((sqrtC z * r) ^ 2).re = (z.re / ‖z‖) * ‖sqrtC z * r‖ ^ 2 := by
  have hn : ‖sqrtC z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, sqrtC_sq]
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [mul_pow, sqrtC_sq, norm_mul, mul_pow, hn, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  field_simp

/-- Control (must fail): the bound without the factor w in the definition is false at w = 0
(the integral alone is 1 there, while ‖0‖/… = 0). -/
theorem ctrl_integral_alone_not_le :
    ¬ ‖∫ s in (0 : ℝ)..1, Complex.exp (-(((s : ℂ) * 0) ^ 2))‖ ≤ 0 := by
  simp

end Karman.BaseC

#print axioms Karman.BaseC.norm_integral_gauss_le
#print axioms Karman.BaseC.norm_erfC_le
#print axioms Karman.BaseC.norm_erfC_le_of_re
#print axioms Karman.BaseC.ctrl_integral_alone_not_le
#print axioms Karman.BaseC.re_sq_sqrtC_mul
