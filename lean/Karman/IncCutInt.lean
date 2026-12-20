import Karman.PotentialIntegrals

/-! Whole-line integrals of the two cutoff weights. -/

open Filter MeasureTheory Real
open scoped Topology

namespace Karman.Wake

private theorem cut_remainder_limit {l : Filter ℝ}
    (h : Tendsto (fun y : ℝ => y⁻¹) l (𝓝 0)) :
    Tendsto (fun y : ℝ => (2 * y ^ 3 - 6 * y) / (3 * (1 + y ^ 2) ^ 3)) l (𝓝 0) := by
  have hi : Tendsto (fun y : ℝ => (2 * (y⁻¹) ^ 3 - 6 * (y⁻¹) ^ 5) /
      (3 * (1 + (y⁻¹) ^ 2) ^ 3)) l (𝓝 0) := by
    simpa using! (((h.pow 3).const_mul 2).sub ((h.pow 5).const_mul 6)).div
      ((((h.pow 2).const_add 1).pow 3).const_mul 3) (by norm_num)
  refine hi.congr fun y => ?_
  by_cases hy : y = 0
  · simp [hy]
  · field_simp <;> ring

theorem inc_cut_int :
    (∫ y : ℝ, 16*y^2/(1+y^2)^4) = π ∧ (∫ y : ℝ, y^2/(1+y^2)^2) = π/2 := by
  have hq : (∫ y : ℝ, ((1 + y ^ 2) ^ 2)⁻¹) = π / 2 := by
    simpa using potential_four (t := 1) one_pos
  have iq : Integrable (fun y : ℝ => ((1 + y ^ 2) ^ 2)⁻¹) :=
    Integrable.of_integral_ne_zero (by rw [hq]; positivity)
  constructor
  · -- Subtract twice the squared kernel to leave an exact derivative.
    have hi : Integrable (fun y : ℝ => 16 * y ^ 2 / (1 + y ^ 2) ^ 4) := by
      have hc : Continuous (fun y : ℝ => 16 * y ^ 2 / (1 + y ^ 2) ^ 4) := by
        fun_prop (disch := intro y; positivity)
      apply (iq.const_mul 16).mono_nonneg hc.aestronglyMeasurable
      · exact Eventually.of_forall fun y => by positivity
      · refine Eventually.of_forall fun y => ?_
        field_simp
        nlinarith [sq_nonneg (y ^ 2)]
    have hd (y : ℝ) : HasDerivAt (fun z : ℝ => (2 * z ^ 3 - 6 * z) / (3 * (1 + z ^ 2) ^ 3))
        (16 * y ^ 2 / (1 + y ^ 2) ^ 4 - 2 * ((1 + y ^ 2) ^ 2)⁻¹) y := by
      have hy := hasDerivAt_id' y
      have hn := ((hy.fun_pow 3).const_mul 2).fun_sub (hy.const_mul 6)
      have hb := (((hy.fun_pow 2).const_add 1).fun_pow 3).const_mul 3
      refine (hn.fun_div hb (by positivity)).congr_deriv ?_
      norm_num
      field_simp
      ring
    have hz := integral_of_hasDerivAt_of_tendsto hd (hi.sub' (iq.const_mul 2))
      (cut_remainder_limit tendsto_inv_atBot_zero) (cut_remainder_limit tendsto_inv_atTop_zero)
    rw [integral_sub hi (iq.const_mul 2), integral_const_mul, hq] at hz
    linarith
  · have he (y : ℝ) : y ^ 2 / (1 + y ^ 2) ^ 2 =
        (1 + y ^ 2)⁻¹ - ((1 + y ^ 2) ^ 2)⁻¹ := by
      field_simp <;> ring
    simp_rw [he]
    rw [integral_sub integrable_inv_one_add_sq iq, integral_univ_inv_one_add_sq, hq]
    ring

#print axioms inc_cut_int

end Karman.Wake
