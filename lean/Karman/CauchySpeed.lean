import Karman.SpeedRef
import Mathlib.Analysis.Complex.Liouville

/-! # Cauchy bounds for the perturbation of the physical crossing speed -/

namespace Karman.Wake

private theorem speed_error_of_disc {c w : ℂ} {f : ℂ → ℂ} {r b m e : ℝ}
    (hd : DifferentiableOn ℂ f (Metric.closedBall c r))
    (hb : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ b)
    (hm : ‖w - deriv f c‖ ≤ m) (hn : 0 < r ∧ m + b / r < e) : ‖w‖ < e := by
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hn.1
    (hd.diffContOnCl_ball (Set.Subset.refl _)) hb
  exact (norm_le_norm_sub_add w (deriv f c)).trans_lt ((add_le_add hm hc).trans_lt hn.2)

/-- Uniform speed error on the search interval, including the change of the base flow. -/
theorem coarse_speed_error {l : ℝ} {v : ℂ} (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (Metric.closedBall (l : ℂ) 0.014))
    (hb : ∀ z ∈ Metric.sphere (l : ℂ) 0.014, ‖f z‖ ≤ (1 + 0.03901 / LC) * T0 * 0.110)
    (hm : ‖v - refSpeed l - deriv f (l : ℂ)‖ ≤
      23.49 * T0 * 0.000042 / ((1 - 0.068 / 0.932) * 0.0000167)) :
    ‖v - refSpeed l‖ < 0.089496 := by
  refine speed_error_of_disc hd hb hm ?_
  simp only [LC, T0, ← Rat.cast_ofScientific (K := ℝ), ← Rat.cast_one (α := ℝ),
    ← Rat.cast_add (α := ℝ), ← Rat.cast_sub (α := ℝ), ← Rat.cast_mul (α := ℝ),
    ← Rat.cast_div (α := ℝ), Rat.cast_pos, Rat.cast_lt]
  decide +kernel

/-- Refined speed error using the smaller disc at the crossing. -/
theorem tight_speed_error {l b m : ℝ} {v : ℂ} (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (Metric.closedBall (l : ℂ) 0.01))
    (hb : ∀ z ∈ Metric.sphere (l : ℂ) 0.01, ‖f z‖ ≤ b)
    (hm : ‖v - refSpeed l - deriv f (l : ℂ)‖ ≤ m)
    (ht : b / 0.01 + m < 0.001509) :
    ‖v - refSpeed l‖ < 0.001509 :=
  speed_error_of_disc hd hb hm ⟨by norm_num, (add_comm _ _).trans_lt ht⟩

#print axioms coarse_speed_error
#print axioms tight_speed_error

end Karman.Wake
