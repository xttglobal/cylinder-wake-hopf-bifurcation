import Karman.PotentialIntegrals

/-! Whole-line potential integrals for the incident field. -/

open Real MeasureTheory

namespace Karman.Wake

theorem inc_bp :
    (∫ y : ℝ, (1 + 2*y^2)⁻¹) = π/√2 ∧
    (∫ y : ℝ, ((1+2*y^2)^2)⁻¹) = π/(2*√2) := by
  have hs := potential_sq (t := 1) zero_lt_one
  have hf := potential_four (t := 1) zero_lt_one
  rw [one_pow, div_one] at hs
  rw [one_pow, one_pow, mul_one] at hf
  have h (y : ℝ) : 2 * y ^ 2 = (√2 * y) ^ 2 := by
    rw [mul_pow, sq_sqrt (by norm_num)]
  simp_rw [h]
  constructor
  · rw [Measure.integral_comp_mul_left (fun z : ℝ => (1 + z ^ 2)⁻¹) (√2),
      abs_of_pos (by positivity), smul_eq_mul, hs, mul_comm, div_eq_mul_inv]
  · rw [Measure.integral_comp_mul_left (fun z : ℝ => ((1 + z ^ 2) ^ 2)⁻¹) (√2),
      abs_of_pos (by positivity), smul_eq_mul, hf]
    field_simp

#print axioms inc_bp

theorem inc_pp (t : ℝ) (ht : 1600 ≤ t) :
    let x := Real.sqrt (Real.sqrt t)
    (∫ z : ℝ, (x/√(t^2+z^2))^2) ≤ π/40 ∧
    (∫ z : ℝ, (x*t/(t^2+z^2))^2) ≤ (π/2)/40 ∧
    (∫ z : ℝ, (x^3/(t^2+z^2))^2) ≤ (π/2)/(40^3) := by
  intro x
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hl : 40 ≤ √t := le_sqrt_of_sq_le (by norm_num; exact ht)
  have hp : 0 < √t := by positivity
  have hx : x ^ 2 = √t := sq_sqrt hp.le
  have hs : (√t) ^ 2 = t := sq_sqrt ht0.le
  have hi (z : ℝ) : (x / √(t ^ 2 + z ^ 2)) ^ 2 = √t * (t ^ 2 + z ^ 2)⁻¹ := by
    rw [div_pow, hx, sq_sqrt (by positivity), div_eq_mul_inv]
  have hf (a : ℝ) : (∫ z : ℝ, (a / (t ^ 2 + z ^ 2)) ^ 2) =
      a ^ 2 * (π / (2 * t ^ 3)) := by
    simp_rw [div_pow, div_eq_mul_inv (a ^ 2)]
    rw [integral_const_mul, potential_four ht0]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hi]
    rw [integral_const_mul, potential_sq ht0]
    refine le_trans (b := π / √t) ?_ (div_le_div_of_nonneg_left pi_pos.le (by norm_num) hl)
    apply le_of_eq
    rw [← hs, Real.sqrt_sq hp.le]
    field_simp
  · rw [hf, mul_pow, hx]
    refine le_trans (b := (π / 2) / √t) ?_
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hl)
    apply le_of_eq
    rw [← hs, Real.sqrt_sq hp.le]
    field_simp
  · rw [hf, ← pow_mul, Nat.mul_comm 3 2, pow_mul, hx]
    refine le_trans (b := (π / 2) / (√t) ^ 3) ?_
      (div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hl 3))
    apply le_of_eq
    rw [← hs, Real.sqrt_sq hp.le]
    field_simp

#print axioms inc_pp

end Karman.Wake
