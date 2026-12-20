import Karman.IncDualRows
import Karman.IncTransverse
import Karman.IncAxialBound
import Karman.IncFourierPrice

namespace Karman.Wake
open MeasureTheory Set
open scoped Real

/-- The two Schur forms and the six Fourier terms in the incident estimate.
The remaining physical hypotheses state the reduction to test functions, including
the actual profiles whose transverse integrals are estimated here. -/
theorem inc_multipliers (l d H J : ℝ) (hl : 23.44 ≤ l)
    (W₁ : Point → ℝ) (hw : ∀ z, |W₁ z| ≤ 0.052)
    (estimates : ∃ (u v w : ℝ → ℝ → ℝ) (p : ℝ),
      (binder_type% h in (inc_transverse l hl u v w)) ∧
      (binder_type% tests in (inc_axial_all (1/(4*8.58)) (p^2))) ∧
      d ≤ 0.00122 * √(0.59 * π / √2) * p + 0.26 * 4.1e-8 * (2 * π * 1600) ^ ((1 : ℝ) / 3) ∧
      ((∀ t : ℝ, 1600 ≤ t → √(∫ z : ℝ, (√(√t)*u t z)^2) ≤ 1.62) →
        (binder_type% tests in (inc_axial_half (1.62^2/(4*√(π*l))) (H^2)))) ∧
      ((∀ t : ℝ, 1600 ≤ t → √(∫ z : ℝ, (√(√t)*u t z)^2) ≤ 1.62) →
        (∀ t : ℝ, 1600 ≤ t → √(∫ z : ℝ, (√(√t)*t*v t z)^2) ≤ 1.6) →
        (∀ t : ℝ, 1600 ≤ t → √(∫ z : ℝ, (√(√t)^3*w t z)^2) ≤ 4.4) →
        (∀ z, |W₁ z| ≤ 0.052) →
        (binder_type% parts in (inc_fourier_price l (1 / √(2*l)) J)))) :
    d ≤ 0.00122 * √(0.59 * π / √2) * √(20 / (4 * 8.58)) +
        0.26 * 4.1e-8 * (2 * π * 1600) ^ ((1 : ℝ) / 3) ∧
    H^2 ≤ 11*1.62^2/(4*√(π*l)) ∧
    let R := 1 / √(2*l)
    J ≤ 1.62*R*√(6/80)*(1+√2/6) +
        1.6*R*√(2/(40*6)) + 2*0.052/l + 4.4*√(1/(40*6))/l +
        R * √(1.62^2 * (0.25+Real.log (1600/6)) / (π*40) + 0.052^2) := by
  obtain ⟨u,v,w,p,h,ha,hd,hh,hj⟩ := estimates
  obtain ⟨hu,hv,hw'⟩ := inc_transverse l hl u v w h
  have hl₀ : 0 < l := lt_of_lt_of_le (by norm_num) hl
  refine ⟨hd.trans ?_, (inc_axial_half _ _ (by positivity) (hh hu)).trans_eq ?_,
    inc_fourier_price l _ J hl₀ (by positivity) (hj hu hv hw' hw)⟩
  · refine add_le_add_left (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity)) _
    exact (inc_axial_all _ _ (by norm_num) ha).trans_eq (by ring)
  · ring

#print axioms inc_multipliers
end Karman.Wake
