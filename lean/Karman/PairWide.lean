import Karman.PairScale

/-! # Paired trial bounds on the closed localization interval -/

namespace Karman.Wake

/-- The radius in `pairDelta` includes both endpoints of the inner interval. -/
theorem pair_wide (l : ℝ) (hl : l ∈ Set.Icc 23.463916 23.464021) :
    ‖(scaled l : ℂ)‖ ≤ 0.028 ∧ ‖(pairS : ℂ)‖ ≤ 0.028 ∧
    ‖(scaled l : ℂ) - (pairS : ℂ)‖ ≤ pairDelta := by
  have bounds : 0 < H0 ∧ (23.46396844 : ℝ) ∈ Set.Icc 23.463916 23.464021 := by
    simp only [H0, Set.mem_Icc, ← Rat.cast_ofScientific (K := ℝ), Rat.cast_pos, Rat.cast_le]
    decide +kernel
  obtain ⟨h0, hc⟩ := bounds
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, pairS]
  refine ⟨(scaled_on_inner hl).le, (scaled_on_inner hc).le, ?_⟩
  rw [scaled, scaled, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos h0, pairDelta]
  apply div_le_div_of_nonneg_right _ h0.le
  exact abs_sub_le_iff.mpr ⟨(sub_le_sub_right hl.2 _).trans (le_max_right _ _),
    (sub_le_sub_left hl.1 _).trans (le_max_left _ _)⟩

#print axioms pair_wide

end Karman.Wake
