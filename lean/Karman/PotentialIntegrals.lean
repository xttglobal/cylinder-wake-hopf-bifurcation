import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Whole-line integrals of the potential kernel and its square. -/

open Filter MeasureTheory Real
open scoped Topology

namespace Karman.Wake

-- The change of variables z = t x works for both powers.
-- Compare OAI/Combinatorics/StripMass/CauchyMatrices.lean, scaled_cauchy.
private theorem potential_scale {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫ z : ℝ, ((t ^ 2 + z ^ 2) ^ n)⁻¹) =
      ((t ^ 2) ^ n)⁻¹ * (t * ∫ x : ℝ, ((1 + x ^ 2) ^ n)⁻¹) := by
  have h (z : ℝ) : ((t ^ 2 + z ^ 2) ^ n)⁻¹ =
      ((t ^ 2) ^ n)⁻¹ * ((1 + (z / t) ^ 2) ^ n)⁻¹ := by
    rw [show t ^ 2 + z ^ 2 = t ^ 2 * (1 + (z / t) ^ 2) by field_simp, mul_pow, mul_inv]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => ((1 + x ^ 2) ^ n)⁻¹) t,
    abs_of_pos ht, smul_eq_mul]

theorem potential_sq {t : ℝ} (ht : 0 < t) :
    (∫ z : ℝ, (t ^ 2 + z ^ 2)⁻¹) = Real.pi / t := by
  have h := potential_scale ht 1
  simp only [pow_one, integral_univ_inv_one_add_sq] at h
  rw [h]
  field_simp

#print axioms potential_sq

private theorem rational_tendsto_zero {l : Filter ℝ}
    (h : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) :
    Tendsto (fun x : ℝ => x / (1 + x ^ 2)) l (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹ / (1 + (x⁻¹) ^ 2)) l (𝓝 0) := by
    simpa using! h.div ((h.pow 2).const_add 1) (by norm_num)
  refine hi.congr fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  · field_simp <;> ring

private theorem potential_four_unit :
    (∫ x : ℝ, ((1 + x ^ 2) ^ 2)⁻¹) = π / 2 := by
  have hc : Continuous (fun x : ℝ => ((1 + x ^ 2) ^ 2)⁻¹) := by
    fun_prop (disch := intro x; positivity)
  have hi : Integrable (fun x : ℝ => ((1 + x ^ 2) ^ 2)⁻¹) := by
    apply integrable_inv_one_add_sq.mono_nonneg hc.aestronglyMeasurable
    · exact Eventually.of_forall fun x => by positivity
    · exact Eventually.of_forall fun x =>
        inv_anti₀ (by positivity) (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg x)) two_ne_zero)
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => (z / (1 + z ^ 2) + arctan z) / 2)
      (((1 + x ^ 2) ^ 2)⁻¹) x := by
    have hx := hasDerivAt_id' x
    have hr := hx.fun_div ((hx.fun_pow 2).const_add 1) (by positivity)
    refine ((hr.fun_add (hasDerivAt_arctan' x)).div_const 2).congr_deriv ?_
    norm_num
    field_simp
    ring
  have hbot := ((rational_tendsto_zero tendsto_inv_atBot_zero).add
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot)).div_const 2
  have htop := ((rational_tendsto_zero tendsto_inv_atTop_zero).add
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop)).div_const 2
  exact (integral_of_hasDerivAt_of_tendsto hd hi hbot htop).trans (by ring)

theorem potential_four {t : ℝ} (ht : 0 < t) :
    (∫ z : ℝ, ((t ^ 2 + z ^ 2) ^ 2)⁻¹) = Real.pi / (2 * t ^ 3) := by
  rw [potential_scale ht, potential_four_unit]
  field_simp

#print axioms potential_four

end Karman.Wake
