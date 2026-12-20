import Karman.PairData
import Karman.TravelScale

/-! # Scaled parameters for the tight patch comparison -/

namespace Karman.Wake

theorem patch_scale (l : ℝ) (hl : l ∈ Set.Ioo 23.4639607 23.4639762) :
    ‖(scaled l : ℂ)‖ ≤ 0.026 ∧ ‖(pairS : ℂ)‖ ≤ 0.026 ∧
    ‖(scaled l : ℂ) - (pairS : ℂ)‖ ≤ 0.000195 := by
  have hc : (23.46396844 : ℝ) ∈ Set.Ioo 23.4639607 23.4639762 := by
    simp only [Set.mem_Ioo, ← Rat.cast_ofScientific (K := ℝ), Rat.cast_lt]
    decide +kernel
  obtain ⟨hs, hd, _⟩ := travel_scale hl
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, pairS]
  exact ⟨hs.le, (travel_scale hc).1.le, hd.le⟩

#print axioms patch_scale

end Karman.Wake
