import Karman.Localization

/-! # Parameter travel in the tight crossing window -/

namespace Karman.Wake

private theorem travel_constants :
    0 < H0 ∧ -0.026 < scaled 23.4639607 ∧ scaled 23.4639762 < 0.026 ∧
    -0.000195 < scaled 23.4639607 - scaled 23.46396844 ∧
    scaled 23.4639762 - scaled 23.46396844 < 0.000195 ∧
    0.01 / H0 + 0.026 ≤ 0.2761 := by
  simp only [scaled, LC, H0, ← Rat.cast_ofScientific (K := ℝ),
    ← Rat.cast_neg (α := ℝ), ← Rat.cast_sub (α := ℝ), ← Rat.cast_div (α := ℝ),
    ← Rat.cast_add (α := ℝ), Rat.cast_pos, Rat.cast_lt, Rat.cast_le]
  decide +kernel

/-- Bound the real parameter, its displacement from the reference point, and
the complex circle used for the Cauchy estimate in the same scaled coordinates. -/
theorem travel_scale {l : ℝ} (hl : l ∈ Set.Ioo 23.4639607 23.4639762) :
    |scaled l| < 0.026 ∧ |scaled l - scaled 23.46396844| < 0.000195 ∧
    (∀ z ∈ Metric.sphere (l : ℂ) 0.01, ‖(z - (LC : ℂ)) / (H0 : ℂ)‖ ≤ 0.2761) := by
  obtain ⟨h0, ha, hb, hc, hd, he⟩ := travel_constants
  have hm : Monotone scaled := fun _ _ h =>
    div_le_div_of_nonneg_right (sub_le_sub_right h LC) h0.le
  have hlo := hm hl.1.le
  have hhi := hm hl.2.le
  have hs := abs_lt.mpr ⟨ha.trans_le hlo, hhi.trans_lt hb⟩
  refine ⟨hs, abs_lt.mpr ⟨hc.trans_le (sub_le_sub_right hlo _),
    (sub_le_sub_right hhi _).trans_lt hd⟩, ?_⟩
  intro z hz
  have hdist : ‖z - (l : ℂ)‖ = 0.01 := by rwa [← dist_eq_norm]
  rw [Complex.norm_div, Complex.norm_of_nonneg h0.le]
  refine (div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub z (l : ℂ) _) h0.le).trans ?_
  rw [hdist, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, add_div]
  rw [scaled, abs_div, abs_of_pos h0] at hs
  exact (add_le_add le_rfl hs.le).trans he

#print axioms travel_scale

end Karman.Wake
