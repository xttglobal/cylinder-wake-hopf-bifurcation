import Karman.TravelScale
import Karman.Statement

/-! # The jet parameter on real and complex neighbourhoods of the crossing -/

namespace Karman.Wake

open Filter Metric
open scoped Topology

theorem jet_real (l : ℝ) : ((l : ℂ) - (LC : ℂ)) / (H0 : ℂ) = (scaled l : ℂ) := by
  rw [scaled, Complex.ofReal_div, Complex.ofReal_sub]

private theorem jet_constants :
    0 < H0 ∧ 0 < (0.015 : ℝ) ∧ (0.014 : ℝ) < 0.015 ∧
    -0.005 ≤ 23.4608 - LC ∧ 23.4671 - LC ≤ 0.005 ∧ 0.015 + 0.005 ≤ H0 := by
  simp only [LC, H0, ← Rat.cast_ofScientific (K := ℝ), ← Rat.cast_neg (α := ℝ),
    ← Rat.cast_sub (α := ℝ), ← Rat.cast_add (α := ℝ), Rat.cast_pos, Rat.cast_lt, Rat.cast_le]
  decide +kernel

/-- The open disc of radius 0.015 controls both neighbourhoods, including
the boundary of the closed disc used for the complex parameter. -/
theorem jet_scale {l : ℝ} (hl : l ∈ J) :
    (∀ᶠ x in 𝓝 l, ‖(scaled x : ℂ)‖ ≤ 1) ∧
    (∀ᶠ z in 𝓝ˢ (Metric.closedBall (l : ℂ) 0.014), ‖(z - (LC : ℂ)) / (H0 : ℂ)‖ ≤ 1) := by
  obtain ⟨h0, hr, hgap, ha, hb, hc⟩ := jet_constants
  have hdist (x y : ℝ) : dist (x : ℂ) (y : ℂ) = |x - y| := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hcenter : dist (l : ℂ) (LC : ℂ) ≤ 0.005 := by
    rw [hdist]
    exact abs_le.mpr ⟨ha.trans (sub_le_sub_right hl.1 LC), (sub_le_sub_right hl.2 LC).trans hb⟩
  have hball (z : ℂ) (hz : dist z (l : ℂ) < 0.015) : ‖(z - (LC : ℂ)) / (H0 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_div, Complex.norm_of_nonneg h0.le, div_le_one h0, ← dist_eq_norm]
    exact (dist_triangle z (l : ℂ) _).trans ((add_le_add hz.le hcenter).trans hc)
  constructor
  · filter_upwards [ball_mem_nhds l hr] with x hx
    rw [← jet_real]
    apply hball
    rwa [hdist, ← Real.dist_eq]
  · have hmem : ball (l : ℂ) 0.015 ∈ 𝓝ˢ (closedBall (l : ℂ) 0.014) :=
      isOpen_ball.mem_nhdsSet.mpr (closedBall_subset_ball hgap)
    filter_upwards [hmem] with z hz using hball z hz

#print axioms jet_real
#print axioms jet_scale

end Karman.Wake
