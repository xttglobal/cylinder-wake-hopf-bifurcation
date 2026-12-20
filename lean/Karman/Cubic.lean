import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum

/-!
# Cubic coefficient bounds

The reciprocal of the relative error disc has centre `1 / (1 - e²)`.
We factor this real centre into the positive scale and bound the induced
error in both coordinates by the same norm estimate.
-/

namespace Karman.Wake

/-- After rescaling the reciprocal to centre one, its error radius is again `e`. -/
private theorem reciprocal_disc {δ : ℂ} {e : ℝ} (hd : ‖δ‖ < e) (he : e < 1) :
    ‖((1 - e ^ 2 : ℝ) : ℂ) / (1 + δ) - 1‖ < e := by
  have hp := (norm_nonneg δ).trans_lt hd
  have he2 := (sq_lt_sq₀ hp.le zero_le_one).mpr he
  rw [one_pow] at he2
  have hd2 := (sq_lt_sq₀ (norm_nonneg _) hp.le).mpr hd
  have hid :
      (e * ‖1 + δ‖) ^ 2 - ‖((1 - e ^ 2 : ℝ) : ℂ) - (1 + δ)‖ ^ 2 =
        (1 - e ^ 2) * (e ^ 2 - ‖δ‖ ^ 2) := by
    simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have h : ‖((1 - e ^ 2 : ℝ) : ℂ) - (1 + δ)‖ < e * ‖1 + δ‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hp.le (norm_nonneg _)), ← sub_pos, hid]
    exact mul_pos (sub_pos.mpr he2) (sub_pos.mpr hd2)
  have hden := pos_of_mul_pos_right ((norm_nonneg _).trans_lt h) hp.le
  rw [div_sub_one (norm_pos_iff.mp hden), Complex.norm_div, div_lt_iff₀ hden]
  exact h

private theorem cubic_loss {z δ : ℂ} (hd : ‖δ‖ < 0.00602)
    (hx : z.re ∈ Set.Ioo 0.9458630 2.4215294)
    (hy : -z.im ∈ Set.Ioo 4.3007249 8.5923913) :
    ‖z * (((1 - 0.00602 ^ 2 : ℝ) : ℂ) / (1 + δ) - 1)‖ < 0.05374111 := by
  have hx0 : 0 < z.re := lt_trans (by norm_num) hx.1
  have hy0 : 0 < -z.im := lt_trans (by norm_num) hy.1
  have hx2 := (sq_lt_sq₀ hx0.le (hx0.trans hx.2).le).mpr hx.2
  have hy2 := (sq_lt_sq₀ hy0.le (hy0.trans hy.2).le).mpr hy.2
  rw [neg_sq] at hy2
  have hz : ‖z‖ < 8.927094 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by norm_num)]
    exact (add_lt_add hx2 hy2).trans (by norm_num)
  rw [Complex.norm_mul]
  have h := reciprocal_disc hd (by norm_num)
  exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hz h.le (norm_nonneg _)
    (by norm_num)).trans (by norm_num)

private theorem cubic_scale {l : ℝ} (hl : l ∈ Set.Ioo 23.4639607 23.4639762) :
    let m := Real.sqrt (0.01336003 ^ 2 + 0.00066265 ^ 2)
    l / (1000000 * m * (1 - 0.00602 ^ 2)) ∈ Set.Ioo 0.001754187 0.00175419 := by
  intro m
  have hm : 0.013376453 < m := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hM : m < 0.013376454 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hmul {a b : ℝ} (hab : a < b) :
      1000000 * a * (1 - 0.00602 ^ 2) < 1000000 * b * (1 - 0.00602 ^ 2) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hab (by norm_num)) (by norm_num)
  have hden : 0 < 1000000 * m * (1 - 0.00602 ^ 2) := lt_trans (by norm_num) (hmul hm)
  constructor
  · rw [lt_div_iff₀ hden]
    exact (mul_lt_mul_of_pos_left (hmul hM) (by norm_num : (0 : ℝ) < 0.001754187)).trans
      (lt_trans (by norm_num) hl.1)
  · rw [div_lt_iff₀ hden]
    exact hl.2.trans (lt_trans (by norm_num)
      (mul_lt_mul_of_pos_left (hmul hm) (by norm_num : (0 : ℝ) < 0.00175419)))

private theorem scaled_coordinate {t x d a b p q : ℝ}
    (ht : t ∈ Set.Ioo 0.001754187 0.00175419) (hx : x ∈ Set.Ioo a b)
    (hd : |d| < 0.05374111) (ha : 0 < a + -0.05374111)
    (hp : p < 0.001754187 * (a + -0.05374111))
    (hq : 0.00175419 * (b + 0.05374111) < q) :
    t * (x + d) ∈ Set.Ioo p q := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hd
  have hlo := add_lt_add hx.1 h₁
  have hhi := add_lt_add hx.2 h₂
  have ht0 : 0 < t := lt_trans (by norm_num) ht.1
  exact ⟨hp.trans (mul_lt_mul_of_pos' ht.1 hlo ha ht0),
    (mul_lt_mul_of_pos' ht.2 hhi (ha.trans hlo) (by norm_num)).trans hq⟩

/-- The real and negative imaginary parts of the normalized cubic coefficient. -/
theorem cubic_bounds {l : ℝ} {z δ : ℂ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hd : ‖δ‖ < 0.00602)
    (hx : z.re ∈ Set.Ioo 0.9458630 2.4215294)
    (hy : -z.im ∈ Set.Ioo 4.3007249 8.5923913) :
    let m := Real.sqrt (0.01336003^2 + 0.00066265^2)
    let F := (l:ℂ) * z / ((1000000:ℂ) * m * (1 + δ))
    F.re ∈ Set.Ioo 0.00156494 0.0043421 ∧ -F.im ∈ Set.Ioo 0.0074500 0.0151670 := by
  intro m F
  let u := 1 - (0.00602 : ℝ) ^ 2
  let t := l / (1000000 * m * u)
  let d := z * ((u : ℂ) / (1 + δ) - 1)
  have ht : t ∈ Set.Ioo 0.001754187 0.00175419 := cubic_scale hl
  have hnorm : ‖d‖ < 0.05374111 := cubic_loss hd hx hy
  have hF : F = (t : ℂ) * (z + d) := by
    have hu : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num [u])
    have hz : z + d = z * (u : ℂ) / (1 + δ) := by
      dsimp only [d]
      rw [mul_sub, mul_one, ← mul_div_assoc]
      ring
    rw [hz]
    dsimp only [F, t]
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      div_mul_div_comm, ← mul_assoc (l : ℂ), mul_right_comm _ (u : ℂ), mul_div_mul_right _ _ hu]
  constructor
  · rw [hF, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re]
    exact scaled_coordinate ht hx ((Complex.abs_re_le_norm d).trans_lt hnorm)
      (by norm_num) (by norm_num) (by norm_num)
  · have hi : -F.im = t * (-z.im + -d.im) := by
      rw [hF, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im]
      ring
    rw [hi]
    have hdim : |-d.im| < 0.05374111 := by
      rw [abs_neg]
      exact (Complex.abs_im_le_norm d).trans_lt hnorm
    exact scaled_coordinate ht hy hdim (by norm_num) (by norm_num) (by norm_num)

#print axioms cubic_bounds

end Karman.Wake
