import Karman.IncBP
import Karman.IncSub

/-! Positive squared norms of the three potential profiles in transverse coordinates. -/

open Real MeasureTheory

namespace Karman.Wake

theorem inc_mpot (l t : ℝ) (hl : 23.44 ≤ l) (ht : 1600 ≤ t) :
    let x := √(√t)
    let z := fun y : ℝ => 2*y*√(l*t+y^2)/l
    let j := fun y : ℝ => 2*(l*t+2*y^2)/(l*√(l*t+y^2))
    let H := fun y => j y * (x/√(t^2+z y^2))^2
    let K := fun y => j y * (x*t/(t^2+z y^2))^2
    let L := fun y => j y * (x^3/(t^2+z y^2))^2
    ((0 < ∫ y, H y) ∧ (∫ y, H y) ≤ (√π/√40)^2) ∧
    ((0 < ∫ y, K y) ∧ (∫ y, K y) ≤ (√(π/2)/√40)^2) ∧
    ((0 < ∫ y, L y) ∧ (∫ y, L y) ≤ (√(π/2)/(40*√40))^2) := by
  intro x z j H K L
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hx : 0 < x := by unfold x; positivity
  have hH : (∫ y, H y) = ∫ u : ℝ, (x/√(t^2+u^2))^2 :=
    (inc_sub l t hl ht (fun u => (x/√(t^2+u^2))^2)).symm
  have hK : (∫ y, K y) = ∫ u : ℝ, (x*t/(t^2+u^2))^2 :=
    (inc_sub l t hl ht (fun u => (x*t/(t^2+u^2))^2)).symm
  have hL : (∫ y, L y) = ∫ u : ℝ, (x^3/(t^2+u^2))^2 :=
    (inc_sub l t hl ht (fun u => (x^3/(t^2+u^2))^2)).symm
  have hpos (a : ℝ) (ha : 0 < a) : 0 < ∫ u : ℝ, (a/(t^2+u^2))^2 := by
    simp_rw [div_pow, div_eq_mul_inv (a ^ 2)]
    rw [integral_const_mul, potential_four ht₀]
    positivity
  obtain ⟨h₁, h₂, h₃⟩ := inc_pp t ht
  rw [hH, hK, hL]
  refine ⟨⟨?_, ?_⟩, ⟨hpos _ (by positivity), ?_⟩, ⟨hpos _ (by positivity), ?_⟩⟩
  · have he (u : ℝ) : (x/√(t^2+u^2))^2 = x^2 * (t^2+u^2)⁻¹ := by
      rw [div_pow, sq_sqrt (by positivity : 0 ≤ t^2+u^2), div_eq_mul_inv]
    simp_rw [he]
    rw [integral_const_mul, potential_sq ht₀]
    positivity
  · rw [div_pow, sq_sqrt pi_pos.le, sq_sqrt (by norm_num)]
    exact h₁
  · rw [div_pow, sq_sqrt (by positivity), sq_sqrt (by norm_num)]
    exact h₂
  · rw [div_pow, sq_sqrt (by positivity), mul_pow, sq_sqrt (by norm_num),
      show (40 : ℝ)^2 * 40 = 40^3 by norm_num]
    exact h₃

#print axioms inc_mpot

end Karman.Wake
