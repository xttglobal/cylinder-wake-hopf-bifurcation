import Karman.JetData
import Karman.SpeedRef
import Mathlib.Analysis.Complex.Liouville

/-! # Moving base flow at the localized crossing -/

noncomputable section
namespace Karman.Wake

/-- Relative derivative loss on the disc about the restricted zero. -/
def jetLoss : ℝ := tightRatio 0.026 1 / (1 - 0.000597)

/-- Inner and outer contributions of the two residuals, each scaled by the gap. -/
def tightMotion : ℝ :=
  let a := directResidual 0.026 0.000597 / 0.088
  let b := adjointResidual 0.026 0.000597 / 0.088
  (0.034 + 1.27 * a / 0.186 + 12.7 * b + 92 * a * b) * 0.00000684 +
    (1.1e-12 + 9e-6 * a / 0.186 + 3.2e-6 * b + a * b / 0.186) * 0.000466

private theorem derivative_loss_at_crossing {r : ℝ} {j : ℂ → ℂ} {A t : ℂ}
    (ht : ‖t‖ < 0.000597) (hd : DifferentiableOn ℂ j (Metric.closedBall 0 1))
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖j z - A * z‖ ≤ r * ‖A‖) :
    ‖deriv j t - A‖ ≤ r / (1 - 0.000597) * ‖A‖ := by
  have hr : (0 : ℝ) < 1 - 0.000597 := by norm_num
  have hs : Metric.closedBall t (1 - 0.000597) ⊆ Metric.closedBall (0 : ℂ) 1 := by
    apply Metric.closedBall_subset_closedBall'
    rw [dist_zero_right]
    exact (add_le_add le_rfl ht.le).trans (sub_add_cancel 1 _).le
  have hd' : DifferentiableOn ℂ (fun z => j z - A * z) (Metric.closedBall 0 1) :=
    hd.sub (differentiableOn_id.const_mul A)
  have hj := (hd.mono hs).differentiableAt (Metric.closedBall_mem_nhds _ hr)
  have hder : HasDerivAt (fun z => j z - A * z) (deriv j t - A) t :=
    hj.hasDerivAt.sub (hasDerivAt_const_mul A)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd'.diffContOnCl_ball hs) (fun z hz => hb z (hs (Metric.sphere_subset_closedBall hz)))
  rwa [hder.deriv, mul_div_right_comm] at hc

private theorem tight_move_constants :
    0 < LC ∧ 0 < T0 ∧ 0 < (23.4608 : ℝ) ∧ (23.4671 : ℝ) < 23.49 ∧
    (0.01139 : ℝ) < 1 ∧ 0 < (0.0000167 : ℝ) := by
  simp only [LC, T0, ← Rat.cast_ofScientific (K := ℝ), ← Rat.cast_one (α := ℝ),
    Rat.cast_pos, Rat.cast_lt]
  decide +kernel

-- Keep the loss and motion symbolic throughout the cancellation of LC.
private theorem move_bound {l q m : ℝ} {v f dj jt A : ℂ}
    (hl : l ∈ J) (ha : 0.0000167 < ‖A‖)
    (ht : ‖jt - A‖ ≤ q * ‖A‖) (hm : ‖dj‖ ≤ LC * m)
    (he : jt * (v - refSpeed l - f) = -(l : ℂ) / LC * T0 * dj)
    (hq : q < 0.01139) :
    ‖v - refSpeed l - f‖ ≤ 23.49 * T0 * m / (0.0000167 * (1 - q)) := by
  obtain ⟨hc, hT, hlo, hhi, hq₀, ha₀⟩ := tight_move_constants
  have hp := hlo.le.trans hl.1
  have hpos := sub_pos.mpr (hq.trans hq₀)
  have hm₀ := nonneg_of_mul_nonneg_right ((norm_nonneg dj).trans hm) hc
  have hj : 0.0000167 * (1 - q) ≤ ‖jt‖ := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left ha.le hpos.le).trans ?_
    rw [sub_mul, one_mul, sub_le_comm]
    rw [norm_sub_rev] at ht
    exact (norm_sub_norm_le A jt).trans ht
  apply (le_div_iff₀' (mul_pos ha₀ hpos)).mpr
  refine (mul_le_mul_of_nonneg_right hj (norm_nonneg _)).trans ?_
  rw [← norm_mul, he, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_of_nonneg hp,
    Complex.norm_of_nonneg hc.le, Complex.norm_of_nonneg hT.le]
  calc
    _ ≤ l / LC * T0 * (LC * m) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg (div_nonneg hp hc.le) hT.le)
    _ = l * T0 * m := by
      rw [← mul_assoc, mul_right_comm _ T0 LC, div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hl.2.trans hhi.le) hT.le) hm₀

/-- Moving part of the speed error from `../karmanhopf/tools/tight.py:37-58`,
retaining the exact expression for the joint comparison reported in `../karmanhopf/runs/final-tight.log:2`. -/
theorem tight_move {l : ℝ} {v f dj A t : ℂ} {j : ℂ → ℂ}
    (hl : l ∈ J) (ha : 0.0000167 < ‖A‖) (ht : ‖t‖ < 0.000597)
    (hd : DifferentiableOn ℂ j (Metric.closedBall 0 1))
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖j z - A * z‖ ≤ tightRatio 0.026 1 * ‖A‖)
    (hm : ‖dj‖ ≤ LC * tightMotion)
    (he : deriv j t * (v - refSpeed l - f) = -(l : ℂ) / LC * T0 * dj)
    (hc : jetLoss < 0.01139) :
    ‖v - refSpeed l - f‖ ≤ 23.49 * T0 * tightMotion / (0.0000167 * (1 - jetLoss)) := by
  have hder : ‖deriv j t - A‖ ≤ jetLoss * ‖A‖ := derivative_loss_at_crossing ht hd hb
  exact move_bound hl ha hder hm he hc

#print axioms tight_move

end Karman.Wake
