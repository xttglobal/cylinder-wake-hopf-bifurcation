import Karman.PairData

/-! # Parameter bounds for the paired trial polynomials -/

namespace Karman.Wake

theorem pair_scale (l : ℝ) (hl : l ∈ Set.Ioo 23.4639607 23.4639762) :
    ‖(scaled l : ℂ)‖ ≤ 0.028 ∧ ‖(pairS : ℂ)‖ ≤ 0.028 ∧
    ‖(scaled l : ℂ) - (pairS : ℂ)‖ ≤ pairDelta := by
  have bounds : 0 < H0 ∧ (23.463916 : ℝ) ≤ 23.4639607 ∧
      (23.4639762 : ℝ) ≤ 23.464021 ∧
      (23.46396844 : ℝ) ∈ Set.Icc 23.463916 23.464021 := by
    simp only [H0, Set.mem_Icc, ← Rat.cast_ofScientific (K := ℝ), Rat.cast_pos, Rat.cast_le]
    decide +kernel
  obtain ⟨h0, ha, hb, hc⟩ := bounds
  have h : l ∈ Set.Icc 23.463916 23.464021 :=
    ⟨ha.trans hl.1.le, hl.2.le.trans hb⟩
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, pairS]
  refine ⟨(scaled_on_inner h).le, (scaled_on_inner hc).le, ?_⟩
  rw [scaled, scaled, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos h0, pairDelta]
  apply div_le_div_of_nonneg_right _ h0.le
  exact abs_sub_le_iff.mpr ⟨(sub_le_sub_right h.2 _).trans (le_max_right _ _),
    (sub_le_sub_left h.1 _).trans (le_max_left _ _)⟩

#print axioms pair_scale

end Karman.Wake
