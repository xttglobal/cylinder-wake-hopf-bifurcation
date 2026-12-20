import Karman.EnvStrip
import Karman.FarOrder01
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The program's elementary column and the polar entries on r ≥ 16000

`notes/lean/envelope/column-position.md`; `notes/lean/envelope-plan.md`, "Piece 2 in the program's units".

* `flux_LC_abs_le`: |F| ≤ 33.1 for F = `Base.flux LC` (= −9509352328556625717/2⁵⁸ = −32.9922 since λ_c = centre), from
  the named data hypothesis `Karman.BaseC.FluxWords` (the six flux words of the pinned spline file, checked by `#guard`
  at elaboration in `FarOrder01`; the kernel never reads the 3 MB string).
* `col_bounds`: for r = e^ξ ≥ 16000 and 0 ≤ θ ≤ π, explicit majorants of the five entries of `colE` (the program's
  elementary column), from s e^{−h} ≤ (λr)^{−1/2}, T s² e^{−h} ≤ 1 and T(1 − c)e^{−h} ≤ 1/2 (h = T(1 − c)).
* `polar_bounds`: from `EnvelopeStripCertified` (the (b) premise of envelope.cpp) and `FluxWords`, on
  ξ ≥ log 16000 inside strips 111–174: |w₀| ≤ .0157 r, |w₁| ≤ .0079 r, |w₃| ≤ .000315 r², (w₂² + w₄²)^{1/2} ≤ .000022 r²
  (worst-case values of the bounds used: .01553 r, .00767 r, .000309 r², .0000024 r²).
-/

noncomputable section
namespace Karman.Wake.EnvStrip
open Real

open private series dyadic splineWords from Karman.BaseData

/-! ## The flux at λ_c -/

lemma LC_eq_center : LC = Base.center := by
  unfold LC Base.center
  push_cast
  norm_num

/-- |F| ≤ 33.1 (F = −32.9922…), from the flux words. -/
theorem flux_LC_abs_le (hW : Karman.BaseC.FluxWords) : |Base.flux LC| ≤ 33.1 := by
  obtain ⟨d0, -, -, -, -, -⟩ := Karman.BaseC.dyadic_flux01 hW
  have hF : Base.flux LC = dyadic splineWords 0 := by
    simp only [Base.flux, series, LC_eq_center, sub_self, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hF, d0, abs_neg, abs_of_pos (by norm_num)]
  norm_num

/-! ## Elementary inequalities -/

/-- 2h e^{−h} ≤ 1 for h ≥ 0 (e^h ≥ 1 + h + h²/2 ≥ 2h). -/
lemma two_mul_exp_neg_le {h : ℝ} (hh : 0 ≤ h) : 2 * h * exp (-h) ≤ 1 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hh
  have h2 : 2 * h ≤ exp h := by nlinarith [sq_nonneg (h - 1)]
  have h3 : exp h * exp (-h) = 1 := by rw [← Real.exp_add]; simp
  have h4 := mul_le_mul_of_nonneg_right h2 (exp_pos (-h)).le
  linarith

/-- An upper bound of τ = 2/(λ_c r) for r ≥ 16000. -/
def εc : ℝ := 54 / 10 ^ 7

/-- The elementary facts on the column's variables (q = √(π/λ)/√r). -/
lemma col_facts (r s c T τ e a : ℝ) (hr : 16000 ≤ r) (hs : 0 ≤ s) (hsc : s ^ 2 + c ^ 2 = 1)
    (hT : T = LC * r / 2) (hτ : τ = 1 / T) (he : e = exp (-(T * (1 - c))))
    (ha : a = e * √(π / LC) / √r) :
    0 < T ∧ 0 < τ ∧ τ ≤ εc ∧ T * τ = 1 ∧ |c| ≤ 1 ∧ s ≤ 1 ∧ 0 ≤ a ∧ a ≤ √(π / LC) / √r ∧
    T * s * a ≤ √π / 2 ∧ T * s ^ 2 * a ≤ √(π / LC) / √r ∧ T * (1 - c) * a ≤ √(π / LC) / √r / 2 := by
  have hLC : (23.46 : ℝ) ≤ LC := by unfold LC; norm_num
  have hr0 : 0 < r := by linarith
  have hT0 : 0 < T := by rw [hT]; positivity
  have hTlo : 187000 ≤ T := by rw [hT]; nlinarith
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hTτ : T * τ = 1 := by rw [hτ]; field_simp
  have hτε : τ ≤ εc := by
    rw [hτ, div_le_iff₀ hT0]; unfold εc; nlinarith
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  have hc2 : -1 ≤ c := by nlinarith [sq_nonneg s, sq_nonneg (c + 1)]
  have hcabs : |c| ≤ 1 := abs_le.mpr ⟨hc2, hc1⟩
  have hs1 : s ≤ 1 := by nlinarith
  have hss : s ^ 2 ≤ 2 * (1 - c) := by nlinarith
  have hh0 : 0 ≤ T * (1 - c) := mul_nonneg hT0.le (by linarith)
  have he0 : 0 ≤ e := by rw [he]; exact (exp_pos _).le
  have he1 : e ≤ 1 := by rw [he]; exact exp_le_one_iff.mpr (by linarith)
  have heh : 2 * (T * (1 - c)) * e ≤ 1 := by rw [he]; exact two_mul_exp_neg_le hh0
  have he2 : 4 * (T * (1 - c)) * e ^ 2 ≤ 1 := by
    have := two_mul_exp_neg_le (by linarith : 0 ≤ 2 * (T * (1 - c)))
    have hx : e ^ 2 = exp (-(2 * (T * (1 - c)))) := by rw [he, ← Real.exp_nat_mul]; ring_nf
    rw [hx]; linarith
  have hA2 : √(π / LC) ^ 2 = π / LC := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ √(π / LC) := Real.sqrt_nonneg _
  have hr2 : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hsr : 0 < √r := Real.sqrt_pos.mpr hr0
  set q := √(π / LC) / √r with hq
  have hq0 : 0 ≤ q := div_nonneg hA0 hsr.le
  have haq : a = e * q := by rw [ha, hq]; ring
  have ha0 : 0 ≤ a := by rw [haq]; positivity
  have haq' : a ≤ q := by rw [haq]; nlinarith
  have hTsa2 : (T * s * a) ^ 2 ≤ π / 4 := by
    have hq2 : q ^ 2 = π / LC / r := by rw [hq, div_pow, hA2, hr2]
    have e1 : (T * s * a) ^ 2 = π / 4 * (LC * r * s ^ 2 * e ^ 2) := by
      rw [haq, mul_pow, mul_pow, mul_pow, hq2, hT]; field_simp; ring
    have e2 : LC * r * s ^ 2 * e ^ 2 ≤ 4 * (T * (1 - c)) * e ^ 2 := by
      have : LC * r * s ^ 2 ≤ LC * r * (2 * (1 - c)) := mul_le_mul_of_nonneg_left hss (by positivity)
      have h4 : 4 * (T * (1 - c)) = LC * r * (2 * (1 - c)) := by rw [hT]; ring
      rw [h4]; exact mul_le_mul_of_nonneg_right this (sq_nonneg e)
    rw [e1]
    have := mul_le_mul_of_nonneg_left (e2.trans he2) (by positivity : (0 : ℝ) ≤ π / 4)
    linarith
  have hsp : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
  have hTsa0 : 0 ≤ T * s * a := by positivity
  have hTsa : T * s * a ≤ √π / 2 := by
    refine (pow_le_pow_iff_left₀ hTsa0 (by positivity) two_ne_zero).mp ?_
    rw [div_pow, hsp]; linarith
  have hTssa : T * s ^ 2 * a ≤ q := by
    have : T * s ^ 2 * a ≤ T * (2 * (1 - c)) * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hss hT0.le) ha0
    have h2 : T * (2 * (1 - c)) * a = (2 * (T * (1 - c)) * e) * q := by rw [haq]; ring
    have h3 := mul_le_mul_of_nonneg_right heh hq0
    linarith
  have hTca : T * (1 - c) * a ≤ q / 2 := by
    have h2 : T * (1 - c) * a = (2 * (T * (1 - c)) * e) * q / 2 := by rw [haq]; ring
    have h3 := mul_le_mul_of_nonneg_right heh hq0
    linarith
  exact ⟨hT0, hτ0, hτε, hTτ, hcabs, hs1, ha0, haq', hTsa, hTssa, hTca⟩

lemma εc_nonneg : (0 : ℝ) ≤ εc := by unfold εc; norm_num

/-- The three factors of the column: 0 ≤ k̃₀ ≤ a, 0 ≤ k̃₁ ≤ (1 + ε)a, 0 ≤ T d̃q ≤ a/2, |D| ≤ (1 + ε)q + ε. -/
lemma col_factors (T τ a q k0 k1 dq D : ℝ) (hT0 : 0 < T) (hτ0 : 0 < τ) (hτε : τ ≤ εc) (hTτ : T * τ = 1)
    (ha0 : 0 ≤ a) (haq : a ≤ q) (hk0 : k0 = a * (1 - τ / 8 + 9 * τ ^ 2 / 128))
    (hk1 : k1 = a * (1 + 3 * τ / 8 - 15 * τ ^ 2 / 128)) (hdq : dq = a * (τ / 2 - 24 * τ ^ 2 / 128))
    (hD : D = k1 - τ) :
    0 ≤ k0 ∧ k0 ≤ a ∧ 0 ≤ k1 ∧ k1 ≤ (1 + εc) * a ∧ 0 ≤ dq ∧ T * dq ≤ a / 2 ∧
      |D| ≤ (1 + εc) * q + εc := by
  have hε1 : εc ≤ 1 / 1000 := by unfold εc; norm_num
  have hτ1 : τ ≤ 1 / 1000 := hτε.trans hε1
  have f0 : 0 ≤ 1 - τ / 8 + 9 * τ ^ 2 / 128 := by nlinarith
  have f0' : 1 - τ / 8 + 9 * τ ^ 2 / 128 ≤ 1 := by nlinarith
  have f1 : 0 ≤ 1 + 3 * τ / 8 - 15 * τ ^ 2 / 128 := by nlinarith
  have f1' : 1 + 3 * τ / 8 - 15 * τ ^ 2 / 128 ≤ 1 + εc := by nlinarith
  have fd : 0 ≤ τ / 2 - 24 * τ ^ 2 / 128 := by nlinarith
  have hk00 : 0 ≤ k0 := by rw [hk0]; exact mul_nonneg ha0 f0
  have hk0a : k0 ≤ a := by rw [hk0]; exact mul_le_of_le_one_right ha0 f0'
  have hk10 : 0 ≤ k1 := by rw [hk1]; exact mul_nonneg ha0 f1
  have hk1a : k1 ≤ (1 + εc) * a := by
    rw [hk1, mul_comm (1 + εc)]; exact mul_le_mul_of_nonneg_left f1' ha0
  have hdq0 : 0 ≤ dq := by rw [hdq]; exact mul_nonneg ha0 fd
  have hTdq : T * dq ≤ a / 2 := by
    have : T * dq = a * (1 / 2 - 24 * τ / 128) := by
      rw [hdq]; linear_combination a * (1 / 2 - 24 * τ / 128) * hTτ
    rw [this]; nlinarith
  have hDb : |D| ≤ (1 + εc) * q + εc := by
    have := εc_nonneg
    have : (1 + εc) * a ≤ (1 + εc) * q := mul_le_mul_of_nonneg_left haq (by linarith)
    rw [hD, abs_le]; constructor <;> nlinarith
  exact ⟨hk00, hk0a, hk10, hk1a, hdq0, hTdq, hDb⟩

/-! ## The five entries -/

section entries
variable {s c T a q k0 k1 dq D R : ℝ}

lemma col_e0 (hR0 : 0 ≤ R) (hc : |c| ≤ 1) (hk00 : 0 ≤ k0) (hk0a : k0 ≤ a) (haq : a ≤ q)
    (hDb : |D| ≤ (1 + εc) * q + εc) :
    |R * (k0 + c * D)| ≤ R * ((2 + εc) * q + εc) := by
  rw [abs_mul, abs_of_nonneg hR0]
  apply mul_le_mul_of_nonneg_left _ hR0
  have hcD : |c * D| ≤ |D| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc
  calc |k0 + c * D| ≤ |k0| + |c * D| := abs_add_le _ _
    _ ≤ (2 + εc) * q + εc := by rw [abs_of_nonneg hk00]; linarith

lemma col_e1 (hR0 : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hDb : |D| ≤ (1 + εc) * q + εc) :
    |R * s * D| ≤ R * ((1 + εc) * q + εc) := by
  rw [abs_mul, abs_mul, abs_of_nonneg hR0, abs_of_nonneg hs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hR0
  have := mul_le_of_le_one_left (abs_nonneg D) hs1
  linarith

lemma col_e2 (hR0 : 0 ≤ R) (hc : |c| ≤ 1) (hT0 : 0 < T) (hk00 : 0 ≤ k0) (hk0a : k0 ≤ a)
    (hTssa : T * s ^ 2 * a ≤ q) (hDb : |D| ≤ (1 + εc) * q + εc) :
    |R * (T * (k0 * s ^ 2) + (1 - 2 * c ^ 2) * D)| ≤ R * ((2 + εc) * q + εc) := by
  rw [abs_mul, abs_of_nonneg hR0]
  apply mul_le_mul_of_nonneg_left _ hR0
  have hc2 : c ^ 2 ≤ 1 := by
    have := sq_abs c; nlinarith [abs_nonneg c]
  have hc2abs : |1 - 2 * c ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg c], by nlinarith [sq_nonneg c]⟩
  have h1 : |T * (k0 * s ^ 2)| ≤ q := by
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hk0a (by positivity : 0 ≤ T * s ^ 2)
    linarith [show T * (k0 * s ^ 2) = T * s ^ 2 * k0 by ring]
  have h2 : |(1 - 2 * c ^ 2) * D| ≤ |D| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc2abs
  calc |T * (k0 * s ^ 2) + (1 - 2 * c ^ 2) * D| ≤ |T * (k0 * s ^ 2)| + |(1 - 2 * c ^ 2) * D| :=
        abs_add_le _ _
    _ ≤ (2 + εc) * q + εc := by linarith

lemma col_e3 (hR0 : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hc : |c| ≤ 1) (hT0 : 0 < T) (hk00 : 0 ≤ k0)
    (hk0a : k0 ≤ a) (hk10 : 0 ≤ k1) (hk1a : k1 ≤ (1 + εc) * a) (hTsa : T * s * a ≤ √π / 2)
    (hDb : |D| ≤ (1 + εc) * q + εc) :
    |-(R * s) * (T * (k1 + c * k0) + 2 * c * D)| ≤
      R * ((2 + εc) * √π / 2 + 2 * (1 + εc) * q + 2 * εc) := by
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hR0, abs_of_nonneg hs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hR0
  have hε := εc_nonneg
  have h1 : |T * (k1 + c * k0) + 2 * c * D| ≤ T * k1 + T * k0 + 2 * |D| := by
    have e1 : |T * (k1 + c * k0)| ≤ T * k1 + T * k0 := by
      rw [abs_mul, abs_of_pos hT0]
      have hck : |c * k0| ≤ k0 := by
        rw [abs_mul, abs_of_nonneg hk00]; exact mul_le_of_le_one_left hk00 hc
      have : |k1 + c * k0| ≤ k1 + k0 := by
        calc |k1 + c * k0| ≤ |k1| + |c * k0| := abs_add_le _ _
          _ ≤ k1 + k0 := by rw [abs_of_nonneg hk10]; linarith
      have := mul_le_mul_of_nonneg_left this hT0.le
      linarith
    have e2 : |2 * c * D| ≤ 2 * |D| := by
      rw [mul_assoc, abs_mul, abs_two, abs_mul]
      have := mul_le_of_le_one_left (abs_nonneg D) hc
      linarith
    calc |T * (k1 + c * k0) + 2 * c * D| ≤ |T * (k1 + c * k0)| + |2 * c * D| := abs_add_le _ _
      _ ≤ T * k1 + T * k0 + 2 * |D| := by linarith
  have hsT : 0 ≤ s * T := mul_nonneg hs hT0.le
  have e1 : s * T * k1 ≤ s * T * ((1 + εc) * a) := mul_le_mul_of_nonneg_left hk1a hsT
  have e2 : s * T * k0 ≤ s * T * a := mul_le_mul_of_nonneg_left hk0a hsT
  have e3 : s * |D| ≤ |D| := mul_le_of_le_one_left (abs_nonneg _) hs1
  have e4 : (1 + εc) * (T * s * a) ≤ (1 + εc) * (√π / 2) := mul_le_mul_of_nonneg_left hTsa (by linarith)
  have e5 : s * (T * k1 + T * k0 + 2 * |D|) =
      (1 + εc) * (T * s * a) + T * s * a + 2 * (s * |D|) + (s * T * k1 - s * T * ((1 + εc) * a)) +
        (s * T * k0 - s * T * a) := by ring
  calc s * |T * (k1 + c * k0) + 2 * c * D| ≤ s * (T * k1 + T * k0 + 2 * |D|) :=
        mul_le_mul_of_nonneg_left h1 hs
    _ ≤ (2 + εc) * √π / 2 + 2 * (1 + εc) * q + 2 * εc := by rw [e5]; linarith

lemma col_e4 (hR0 : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hc : |c| ≤ 1) (hT0 : 0 < T) (hk00 : 0 ≤ k0)
    (hk0a : k0 ≤ a) (hdq0 : 0 ≤ dq) (hTdq : T * dq ≤ a / 2) (haq : a ≤ q)
    (hTca : T * (1 - c) * a ≤ q / 2) (hDb : |D| ≤ (1 + εc) * q + εc) :
    |-(R * s) * (T * ((c - 1) * k0 - dq) + 2 * c * D)| ≤
      R * ((3 + 2 * εc) * q + 2 * εc) := by
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hR0, abs_of_nonneg hs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hR0
  have hc1 : 0 ≤ 1 - c := by have := (abs_le.mp hc).2; linarith
  have hA := mul_nonneg (mul_nonneg hT0.le hc1) hk00
  have hB := mul_nonneg hT0.le hdq0
  have h1 : |T * ((c - 1) * k0 - dq) + 2 * c * D| ≤ T * (1 - c) * k0 + T * dq + 2 * |D| := by
    have e1 : |T * ((c - 1) * k0 - dq)| ≤ T * (1 - c) * k0 + T * dq := by
      have : T * ((c - 1) * k0 - dq) = -(T * (1 - c) * k0 + T * dq) := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith)]
    have e2 : |2 * c * D| ≤ 2 * |D| := by
      rw [mul_assoc, abs_mul, abs_two, abs_mul]
      have := mul_le_of_le_one_left (abs_nonneg D) hc
      linarith
    calc |T * ((c - 1) * k0 - dq) + 2 * c * D| ≤ |T * ((c - 1) * k0 - dq)| + |2 * c * D| :=
          abs_add_le _ _
      _ ≤ T * (1 - c) * k0 + T * dq + 2 * |D| := by linarith
  have h3 : T * (1 - c) * k0 ≤ T * (1 - c) * a :=
    mul_le_mul_of_nonneg_left hk0a (mul_nonneg hT0.le hc1)
  have h4 : 0 ≤ T * (1 - c) * k0 + T * dq + 2 * |D| := by
    have := abs_nonneg D
    linarith
  calc s * |T * ((c - 1) * k0 - dq) + 2 * c * D| ≤ s * (T * (1 - c) * k0 + T * dq + 2 * |D|) :=
        mul_le_mul_of_nonneg_left h1 hs
    _ ≤ T * (1 - c) * k0 + T * dq + 2 * |D| := mul_le_of_le_one_left h4 hs1
    _ ≤ (3 + 2 * εc) * q + 2 * εc := by linarith

end entries

/-! ## The column majorants -/

/-- q(r) = √(π/λ_c)/√r. -/
def qr (r : ℝ) : ℝ := √(π / LC) / √r
/-- |colE 0| ≤ r·K0(r). -/
def K0 (r : ℝ) : ℝ := ((2 + εc) * qr r + εc) / (4 * π)
/-- |colE 1| ≤ r·K1(r). -/
def K1 (r : ℝ) : ℝ := ((1 + εc) * qr r + εc) / (4 * π)
/-- |colE 3| ≤ r²·K3(r). -/
def K3 (r : ℝ) : ℝ := ((2 + εc) * √π / 2 + 2 * (1 + εc) * qr r + 2 * εc) / (4 * π * r)
/-- (colE 2² + colE 4²)^{1/2} ≤ r²·K24(r). -/
def K24 (r : ℝ) : ℝ := ((5 + 3 * εc) * qr r + 3 * εc) / (4 * π * r)

lemma sqrt_sq_add_le (x y : ℝ) : √(x ^ 2 + y ^ 2) ≤ |x| + |y| := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

/-- **Column majorants** on r = e^ξ ≥ 16000, 0 ≤ θ ≤ π. -/
theorem col_bounds {ξ θ : ℝ} (hr : 16000 ≤ exp ξ) (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    |colE ξ θ 0| ≤ exp ξ * K0 (exp ξ) ∧ |colE ξ θ 1| ≤ exp ξ * K1 (exp ξ) ∧
    |colE ξ θ 3| ≤ exp ξ ^ 2 * K3 (exp ξ) ∧
    √(colE ξ θ 2 ^ 2 + colE ξ θ 4 ^ 2) ≤ exp ξ ^ 2 * K24 (exp ξ) := by
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 hπ
  set r := exp ξ with hrdef
  set s := sin θ
  set c := cos θ
  set T := LC * r / 2 with hT
  set τ := 1 / T with hτ
  set e := exp (-(T * (1 - c))) with he
  set a := e * √(π / LC) / √r with ha
  set k0 := a * (1 - τ / 8 + 9 * τ ^ 2 / 128) with hk0
  set k1 := a * (1 + 3 * τ / 8 - 15 * τ ^ 2 / 128) with hk1
  set dq := a * (τ / 2 - 24 * τ ^ 2 / 128) with hdq
  set D := k1 - τ with hD
  set R := r / (4 * π) with hR
  have E0 : colE ξ θ 0 = R * (k0 + c * D) := rfl
  have E1 : colE ξ θ 1 = R * s * D := rfl
  have E2 : colE ξ θ 2 = R * (T * (k0 * s ^ 2) + (1 - 2 * c ^ 2) * D) := rfl
  have E3 : colE ξ θ 3 = -(R * s) * (T * (k1 + c * k0) + 2 * c * D) := rfl
  have E4 : colE ξ θ 4 = -(R * s) * (T * ((c - 1) * k0 - dq) + 2 * c * D) := rfl
  obtain ⟨hT0, hτ0, hτε, hTτ, hc, hs1, ha0, haq, hTsa, hTssa, hTca⟩ :=
    col_facts r s c T τ e a hr hs (sin_sq_add_cos_sq θ) rfl rfl rfl rfl
  obtain ⟨hk00, hk0a, hk10, hk1a, hdq0, hTdq, hDb⟩ :=
    col_factors T τ a (√(π / LC) / √r) k0 k1 dq D hT0 hτ0 hτε hTτ ha0 haq rfl rfl rfl rfl
  have hr0 : 0 < r := by linarith
  have hR0 : 0 ≤ R := by positivity
  have hq : √(π / LC) / √r = qr r := rfl
  rw [hq] at hDb haq hTssa hTca
  have b0 := col_e0 hR0 hc hk00 hk0a haq hDb
  have b1 := col_e1 hR0 hs hs1 hDb
  have b2 := col_e2 hR0 hc hT0 hk00 hk0a hTssa hDb
  have b3 := col_e3 hR0 hs hs1 hc hT0 hk00 hk0a hk10 hk1a hTsa hDb
  have b4 := col_e4 hR0 hs hs1 hc hT0 hk00 hk0a hdq0 hTdq haq hTca hDb
  have hpi := pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [E0]; refine b0.trans (le_of_eq ?_); rw [hR, K0]; ring
  · rw [E1]; refine b1.trans (le_of_eq ?_); rw [hR, K1]; ring
  · rw [E3]; refine b3.trans (le_of_eq ?_); rw [hR, K3]; field_simp
  · rw [E2, E4]
    refine (sqrt_sq_add_le _ _).trans ?_
    have : r ^ 2 * K24 r = R * ((2 + εc) * qr r + εc) + R * ((3 + 2 * εc) * qr r + 2 * εc) := by
      rw [hR, K24]; field_simp; ring
    rw [this]; exact add_le_add b2 b4

/-! ## The remainders from the (b) premise -/

/-- From the four tests: |v₀| ≤ ec₀ + 7/r, |v₁| ≤ ec₁/√r + 7/r, (v₂² + v₄²)^{1/2} ≤ ec₂ + 14/r,
|v₃| ≤ ec₃√r + 14/r, with v_i = w_i − F·Ẽ_i. -/
lemma v_bounds (h : EnvelopeStripCertified) {ξ θ : ℝ} (h1 : Base.bx 111 ≤ ξ) (h2 : ξ ≤ Base.bx 174)
    (h0 : 0 ≤ θ) (hπ : θ ≤ π) (hC : ContDiffAt ℝ 2 Pin (ξ, θ)) :
    let v : Fin 5 → ℝ := fun i => polarW ξ θ i - Base.flux LC * colE ξ θ i
    |v 0| ≤ ec 0 + 7 / exp ξ ∧ |v 1| ≤ ec 1 / √(exp ξ) + 7 / exp ξ ∧
    √(v 2 ^ 2 + v 4 ^ 2) ≤ ec 2 + 14 / exp ξ ∧ |v 3| ≤ ec 3 * √(exp ξ) + 14 / exp ξ := by
  intro v
  obtain ⟨t0, t1, t2, t3⟩ := h ξ θ h1 h2 h0 hπ hC
  set r := exp ξ with hr
  set g := 1 + LC * r * (1 - cos θ) with hg
  have hr0 : 0 < r := exp_pos ξ
  have hLC : 0 < LC := by unfold LC; norm_num
  have hg1 : 1 ≤ g := by
    have : 0 ≤ LC * r * (1 - cos θ) := mul_nonneg (by positivity) (by linarith [cos_le_one θ])
    linarith
  have hsg : 1 ≤ √g := by rw [Real.le_sqrt' one_pos]; linarith
  have hsr : 0 < √r := Real.sqrt_pos.mpr hr0
  have hsr2 : √r * √r = r := Real.mul_self_sqrt hr0.le
  have hq1 : r / (1 + r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hq0 : 0 ≤ r / (1 + r) := by positivity
  have hsq1 : √(r / (1 + r)) ≤ 1 := Real.sqrt_le_one.mpr hq1
  have hsq0 : 0 ≤ √(r / (1 + r)) := Real.sqrt_nonneg _
  have hec : ∀ k, 0 ≤ ec k := fun k => by
    unfold ec; fin_cases k <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : ec 0 * √(r / (1 + r)) ≤ ec 0 * √g := by
      have := mul_le_mul_of_nonneg_left (hsq1.trans hsg) (hec 0); linarith
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < √g)
    have : (ec 0 + 7 / r) * √g = ec 0 * √g + 7 * √g / r := by ring
    linarith
  · refine le_of_mul_le_mul_right ?_ hsr
    have e1 : ec 1 * (r / (1 + r)) ≤ ec 1 := mul_le_of_le_one_right (hec 1) hq1
    have h7 : 7 / r * √r = 7 / √r := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hr0.ne' hsr.ne', mul_assoc, hsr2]
    have : (ec 1 / √r + 7 / r) * √r = ec 1 + 7 / √r := by
      rw [add_mul, h7, div_mul_cancel₀ _ hsr.ne']
    linarith
  · have e0 : √(r / (1 + r)) ^ 3 ≤ 1 := pow_le_one₀ hsq0 hsq1
    have e1 : ec 2 * √(r / (1 + r)) ^ 3 ≤ ec 2 * √g := by
      have := mul_le_mul_of_nonneg_left (e0.trans hsg) (hec 2); linarith
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < √g)
    have : (ec 2 + 14 / r) * √g = ec 2 * √g + 14 * √g / r := by ring
    linarith
  · have hg0 : 0 < g := by linarith
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < g / √r)
    have e1 : ec 3 * (r / (1 + r)) ≤ ec 3 * g := by
      have := mul_le_mul_of_nonneg_left (hq1.trans hg1) (hec 3); linarith
    have : (ec 3 * √r + 14 / r) * (g / √r) = ec 3 * g + 14 * g / (r * √r) := by
      field_simp
    have h3 : |v 3| * (g / √r) = |v 3| * g / √r := by ring
    linarith

/-! ## The polar entries on r ≥ 16000 -/

/-- The Euclidean triangle inequality in the plane. -/
lemma sqrt_add_sq_le (a b c d : ℝ) : √((a + b) ^ 2 + (c + d) ^ 2) ≤ √(a ^ 2 + c ^ 2) + √(b ^ 2 + d ^ 2) := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + c ^ 2)
  have h2 := Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 + d ^ 2)
  have h3 : a * b + c * d ≤ √(a ^ 2 + c ^ 2) * √(b ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)]))
  nlinarith

lemma inv4pi_mul_le {X : ℝ} (hX : 0 ≤ X) : X / (4 * π) ≤ X * 0.079578 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pi_gt_d6]

lemma K_numeric {r : ℝ} (hr : 16000 ≤ r) :
    K0 r ≤ 0.00046270 ∧ K1 r ≤ 0.00023156 ∧ K3 r ≤ 0.0000088446 ∧ K24 r ≤ 0.00000007232 := by
  have hr0 : 0 < r := by linarith
  have hA : √(π / LC) ≤ 0.36595 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by unfold LC; norm_num)]
    unfold LC; nlinarith [pi_lt_d6]
  have hsr : 126 ≤ √r := by rw [Real.le_sqrt' (by norm_num)]; linarith
  have hq : qr r ≤ 0.0029044 := by
    unfold qr; rw [div_le_iff₀ (by linarith)]; nlinarith [Real.sqrt_nonneg (π / LC)]
  have hq0 : 0 ≤ qr r := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsp : √π ≤ 1.77246 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [pi_lt_d6]
  have hsp0 := Real.sqrt_nonneg π
  have hε : εc = 54 / 10 ^ 7 := rfl
  have hε0 : (0 : ℝ) ≤ εc := εc_nonneg
  have hinv : 1 / r ≤ 1 / 16000 := one_div_le_one_div_of_le (by norm_num) hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold K0
    refine (inv4pi_mul_le (by positivity)).trans ?_
    rw [hε] at *; nlinarith
  · unfold K1
    refine (inv4pi_mul_le (by positivity)).trans ?_
    rw [hε] at *; nlinarith
  · unfold K3
    set Y := (2 + εc) * √π / 2 + 2 * (1 + εc) * qr r + 2 * εc
    have hY0 : 0 ≤ Y := by positivity
    have hY : Y ≤ 1.77829 := by simp only [Y]; rw [hε] at *; nlinarith
    rw [mul_comm (4 * π) r, ← div_div]
    refine (inv4pi_mul_le (by positivity)).trans ?_
    rw [div_eq_mul_one_div Y r]
    have := mul_le_mul hY hinv (by positivity) (by norm_num)
    nlinarith
  · unfold K24
    set Y := (5 + 3 * εc) * qr r + 3 * εc
    have hY0 : 0 ≤ Y := by positivity
    have hY : Y ≤ 0.014539 := by simp only [Y]; rw [hε] at *; nlinarith
    rw [mul_comm (4 * π) r, ← div_div]
    refine (inv4pi_mul_le (by positivity)).trans ?_
    rw [div_eq_mul_one_div Y r]
    have := mul_le_mul hY hinv (by positivity) (by norm_num)
    nlinarith

lemma ec_numeric : ec 0 ≤ 3.4179 ∧ ec 1 ≤ 0.6569 ∧ ec 2 ≤ 5.1775 ∧ ec 3 ≤ 33.2073 := by
  have a0 : ec 0 = 11 / 10 * (331 / 10) ^ 2 * 2836 / 1000000 := rfl
  have a1 : ec 1 = 11 / 10 * (331 / 10) ^ 2 * 545 / 1000000 := rfl
  have a2 : ec 2 = 11 / 10 * (331 / 10) ^ 2 * 4296 / 1000000 := rfl
  have a3 : ec 3 = 11 / 10 * (331 / 10) ^ 2 * 27554 / 1000000 := rfl
  rw [a0, a1, a2, a3]
  norm_num

/-- **Polar bounds on r ≥ 16000** from the (b) premise of envelope.cpp and the flux words. -/
theorem polar_bounds (h : EnvelopeStripCertified) (hW : Karman.BaseC.FluxWords) {ξ θ : ℝ}
    (hξ : Real.log 16000 ≤ ξ) (h1 : Base.bx 111 ≤ ξ) (h2 : ξ ≤ Base.bx 174) (h0 : 0 ≤ θ) (hπ : θ ≤ π)
    (hC : ContDiffAt ℝ 2 Pin (ξ, θ)) :
    |polarW ξ θ 0| ≤ 0.0157 * exp ξ ∧ |polarW ξ θ 1| ≤ 0.0079 * exp ξ ∧
    |polarW ξ θ 3| ≤ 0.000315 * exp ξ ^ 2 ∧
    √(polarW ξ θ 2 ^ 2 + polarW ξ θ 4 ^ 2) ≤ 0.000022 * exp ξ ^ 2 := by
  have hr : 16000 ≤ exp ξ := by
    have := Real.exp_le_exp.mpr hξ; rwa [Real.exp_log (by norm_num)] at this
  obtain ⟨c0, c1, c3, c24⟩ := col_bounds hr h0 hπ
  obtain ⟨v0, v1, v24, v3⟩ := v_bounds h h1 h2 h0 hπ hC
  simp only at v0 v1 v24 v3
  obtain ⟨k0, k1, k3, k24⟩ := K_numeric hr
  obtain ⟨e0, e1, e2, e3⟩ := ec_numeric
  have hF := flux_LC_abs_le hW
  set r := exp ξ
  set F := Base.flux LC
  have hr0 : 0 < r := by linarith
  have hsr : 126 ≤ √r := by rw [Real.le_sqrt' (by norm_num)]; linarith
  have hsr2 : √r * √r = r := Real.mul_self_sqrt hr0.le
  have hr2 : 16000 * r ≤ r ^ 2 := by nlinarith
  have h7 : 7 / r ≤ 0.001 := by rw [div_le_iff₀ hr0]; linarith
  have h14 : 14 / r ≤ 0.001 := by rw [div_le_iff₀ hr0]; linarith
  have hFE : ∀ i, |polarW ξ θ i| ≤ |polarW ξ θ i - F * colE ξ θ i| + 33.1 * |colE ξ θ i| := fun i => by
    calc |polarW ξ θ i| = |(polarW ξ θ i - F * colE ξ θ i) + F * colE ξ θ i| := by ring_nf
      _ ≤ |polarW ξ θ i - F * colE ξ θ i| + |F * colE ξ θ i| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]; gcongr
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hFE 0
    have : 33.1 * |colE ξ θ 0| ≤ 33.1 * (r * 0.00046270) :=
      mul_le_mul_of_nonneg_left (c0.trans (mul_le_mul_of_nonneg_left k0 hr0.le)) (by norm_num)
    linarith
  · have := hFE 1
    have : 33.1 * |colE ξ θ 1| ≤ 33.1 * (r * 0.00023156) :=
      mul_le_mul_of_nonneg_left (c1.trans (mul_le_mul_of_nonneg_left k1 hr0.le)) (by norm_num)
    have : ec 1 / √r ≤ 0.6569 / 126 := div_le_div₀ (by norm_num) e1 (by norm_num) hsr
    linarith
  · have := hFE 3
    have : 33.1 * |colE ξ θ 3| ≤ 33.1 * (r ^ 2 * 0.0000088446) :=
      mul_le_mul_of_nonneg_left (c3.trans (mul_le_mul_of_nonneg_left k3 (sq_nonneg r))) (by norm_num)
    have hrs : 126 * √r ≤ r := by nlinarith
    have : ec 3 * √r ≤ 33.2073 * √r := mul_le_mul_of_nonneg_right e3 (Real.sqrt_nonneg _)
    have hsq : 2016000 * √r ≤ r ^ 2 := by linarith
    linarith
  · have hw2 : polarW ξ θ 2 = (polarW ξ θ 2 - F * colE ξ θ 2) + F * colE ξ θ 2 := by ring
    have hw4 : polarW ξ θ 4 = (polarW ξ θ 4 - F * colE ξ θ 4) + F * colE ξ θ 4 := by ring
    have ht := sqrt_add_sq_le (polarW ξ θ 2 - F * colE ξ θ 2) (F * colE ξ θ 2)
      (polarW ξ θ 4 - F * colE ξ θ 4) (F * colE ξ θ 4)
    rw [← hw2, ← hw4] at ht
    have hFc : √((F * colE ξ θ 2) ^ 2 + (F * colE ξ θ 4) ^ 2) = |F| * √(colE ξ θ 2 ^ 2 + colE ξ θ 4 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg F)]; ring_nf
    have : |F| * √(colE ξ θ 2 ^ 2 + colE ξ θ 4 ^ 2) ≤ 33.1 * (r ^ 2 * 0.00000007232) :=
      mul_le_mul hF (c24.trans (mul_le_mul_of_nonneg_left k24 (sq_nonneg r))) (Real.sqrt_nonneg _)
        (by norm_num)
    rw [hFc] at ht
    linarith

end Karman.Wake.EnvStrip

#print axioms Karman.Wake.EnvStrip.flux_LC_abs_le
#print axioms Karman.Wake.EnvStrip.col_bounds
#print axioms Karman.Wake.EnvStrip.polar_bounds
