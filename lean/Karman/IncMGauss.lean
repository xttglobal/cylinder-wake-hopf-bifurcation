import Karman.IncGM
import Karman.IncBP

/-! Squared norm bounds for the incident Gaussian and potential profiles. -/

open Real MeasureTheory

namespace Karman.Wake

theorem inc_mgauss :
    let d := fun y : ℝ => 0.414 * (1+y^2/18000)
    let G := fun y => d y*Real.exp (-2*y^2)
    let H := fun y => d y*(1+2*y^2)^2*Real.exp (-2*y^2)
    let I := fun y => d y*y^2*Real.exp (-2*y^2)
    let P := fun y : ℝ => (0.59/1600)*(1+2*y^2)⁻¹
    let Q := fun y : ℝ => (0.59/1600)*((1+2*y^2)^2)⁻¹
    ((0 < ∫ y, G y) ∧ (∫ y, G y) ≤ (√(0.414*√(π/2)*(1+1/72000)))^2) ∧
    ((0 < ∫ y, H y) ∧ (∫ y, H y) ≤
        (√(0.414*√(π/2)*(2.75+(1/4+4*3/16+4*15/64)/18000)))^2) ∧
    ((0 < ∫ y, I y) ∧ (∫ y, I y) ≤ (√(0.414*√(π/2)*(1/4+3/(16*18000))))^2) ∧
    ((0 < ∫ y, P y) ∧ (∫ y, P y) ≤ (√(0.59*π/√2)/40)^2) ∧
    ((0 < ∫ y, Q y) ∧ (∫ y, Q y) ≤ (√(0.59*π/(2*√2))/40)^2) := by
  intro d G H I P Q
  obtain ⟨hg, hh, hi⟩ := inc_gm
  obtain ⟨hp, hq⟩ := inc_bp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold G d
    simp only [mul_assoc (0.414 : ℝ)]
    rw [integral_const_mul, hg, sq_sqrt (by positivity)]
    exact ⟨by positivity, le_rfl⟩
  · unfold H d
    simp only [mul_assoc (0.414 : ℝ)]
    rw [integral_const_mul, hh, sq_sqrt (by positivity)]
    exact ⟨by positivity, le_rfl⟩
  · unfold I d
    simp only [mul_assoc (0.414 : ℝ)]
    rw [integral_const_mul, hi, sq_sqrt (by positivity)]
    exact ⟨by positivity, le_rfl⟩
  · unfold P
    rw [integral_const_mul, hp, div_pow, sq_sqrt (by positivity)]
    exact ⟨by positivity, le_of_eq (by ring)⟩
  · unfold Q
    rw [integral_const_mul, hq, div_pow, sq_sqrt (by positivity)]
    exact ⟨by positivity, le_of_eq (by ring)⟩

#print axioms inc_mgauss

end Karman.Wake
