import Karman.SpeedRef
import Mathlib.Analysis.Complex.Liouville

/-! # Derivative loss at the zero and the speed error from the moving base flow -/

namespace Karman.Wake

/-- At every trial zero the radius 0.932 disc still lies in the unit disc. -/
theorem jet_derivative_loss {e : ℂ → ℂ} {A t : ℂ}
    (hd : DifferentiableOn ℂ e (Metric.closedBall 0 1)) (ht : ‖t‖ ≤ 0.068)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖e z - A * z‖ ≤ 0.068 * ‖A‖) :
    ‖deriv e t - A‖ ≤ 0.068 / 0.932 * ‖A‖ := by
  have hr : (0 : ℝ) < 0.932 := by norm_num
  have hs : Metric.closedBall t 0.932 ⊆ Metric.closedBall (0 : ℂ) 1 := by
    apply Metric.closedBall_subset_closedBall'
    rw [dist_zero_right]
    exact (add_le_add le_rfl ht).trans (by norm_num)
  have hd' : DifferentiableOn ℂ (fun z => e z - A * z) (Metric.closedBall 0 1) :=
    hd.sub (differentiableOn_id.const_mul A)
  have he := (hd.mono hs).differentiableAt (Metric.closedBall_mem_nhds _ hr)
  have hder : HasDerivAt (fun z => e z - A * z) (deriv e t - A) t :=
    he.hasDerivAt.sub (hasDerivAt_const_mul A)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd'.diffContOnCl_ball hs) (fun z hz => hb z (hs (Metric.sphere_subset_closedBall hz)))
  rwa [hder.deriv, mul_div_right_comm] at hc

private theorem moving_constants :
    0 < LC ∧ 0 < T0 ∧ 0 < (23.4608 : ℝ) ∧ (23.4671 : ℝ) < 23.49 ∧
    0 < (1 - 0.068 / 0.932 : ℝ) ∧ 0 < (0.0000167 : ℝ) ∧ 0 < (0.000042 : ℝ) := by
  simp only [LC, T0, ← Rat.cast_ofScientific (K := ℝ), ← Rat.cast_one (α := ℝ),
    ← Rat.cast_sub (α := ℝ), ← Rat.cast_div (α := ℝ), Rat.cast_pos, Rat.cast_lt]
  decide +kernel

/-- Bound the speed contribution from the moving base flow after canceling its scale. -/
theorem moving_speed {l : ℝ} {v f dj jt A : ℂ}
    (hl : l ∈ J) (ha : 0.0000167 < ‖A‖)
    (ht : ‖jt - A‖ ≤ 0.068 / 0.932 * ‖A‖) (hb : ‖dj‖ ≤ LC * 0.000042)
    (he : jt * (v - refSpeed l - f) = -(l : ℂ) / LC * T0 * dj) :
    ‖v - refSpeed l - f‖ ≤ 23.49 * T0 * 0.000042 / ((1 - 0.068 / 0.932) * 0.0000167) := by
  obtain ⟨hc, hT, hlo, hhi, hq, ha₀, hb₀⟩ := moving_constants
  have hp := hlo.le.trans hl.1
  have hj : (1 - 0.068 / 0.932) * 0.0000167 ≤ ‖jt‖ := by
    refine (mul_le_mul_of_nonneg_left ha.le hq.le).trans ?_
    rw [sub_mul, one_mul, sub_le_comm]
    rw [norm_sub_rev] at ht
    exact (norm_sub_norm_le A jt).trans ht
  apply (le_div_iff₀' (mul_pos hq ha₀)).mpr
  refine (mul_le_mul_of_nonneg_right hj (norm_nonneg _)).trans ?_
  rw [← norm_mul, he, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_of_nonneg hp,
    Complex.norm_of_nonneg hc.le, Complex.norm_of_nonneg hT.le]
  calc
    _ ≤ l / LC * T0 * (LC * 0.000042) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (div_nonneg hp hc.le) hT.le)
    _ = l * T0 * 0.000042 := by
      rw [← mul_assoc, mul_right_comm _ T0 LC, div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hl.2.trans hhi.le) hT.le) hb₀.le

#print axioms jet_derivative_loss
#print axioms moving_speed

end Karman.Wake
