import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp

/-! Half-line estimates for the low-frequency cutoff and the two longitudinal derivatives. -/

open MeasureTheory Set

namespace Karman.Wake

/-- The integral of the common decay profile from 1600 to infinity is 1/20. -/
private lemma inc_long_tail {x b : ℝ} {f : ℝ → ℝ}
    (hx : x^2 ≤ ∫ t in Ioi (1600 : ℝ), f t) (hb : 0 ≤ b)
    (hf : ∀ t ∈ Ioi (1600 : ℝ), 0 ≤ f t ∧ f t ≤ 20 * b^2 / (t * Real.sqrt t)) :
    x ≤ b := by
  have hp : -(1 + 1/2 : ℝ) < -1 := by norm_num
  have hc : (0 : ℝ) < 1600 := by norm_num
  refine le_of_sq_le_sq (hx.trans ?_) hb
  calc
    _ ≤ ∫ t in Ioi (1600 : ℝ), 20 * b^2 * t ^ (-(1 + 1/2) : ℝ) := by
      refine setIntegral_mono_of_nonneg (fun t ht => (hf t ht).1) ?_
        ((integrableOn_Ioi_rpow_of_lt hp hc).const_mul _)
      intro t ht
      have ht' : 0 < t := hc.trans ht
      rw [Real.rpow_neg ht'.le, Real.rpow_add ht', Real.rpow_one, ← Real.sqrt_eq_rpow,
        ← div_eq_mul_inv]
      exact (hf t ht).2
    _ = b^2 := by
      have hs : Real.sqrt 1600 = 40 := by
        rw [show (1600 : ℝ) = 40^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hc,
        show -(1 + 1/2 : ℝ) + 1 = -(1/2) by norm_num,
        Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow, hs]
      ring

/-- The slice estimates for the three cutoff terms give their respective norm bounds. -/
theorem inc_long_price (D x y z : ℝ) (hD : 0 ≤ D) (f g h : ℝ → ℝ)
    (hx : x^2 ≤ ∫ t in Ioi (1600:ℝ), f t)
    (hy : y^2 ≤ ∫ t in Ioi (1600:ℝ), g t)
    (hz : z^2 ≤ ∫ t in Ioi (1600:ℝ), h t)
    (hf : ∀ t ∈ Ioi (1600:ℝ), 0 ≤ f t ∧ f t ≤ (1.62*D)^2 / Real.sqrt t * (1/(4*(t/6))))
    (hg : ∀ t ∈ Ioi (1600:ℝ), 0 ≤ g t ∧ g t ≤ (1.62*D)^2 / Real.sqrt t * (1/(2*(t/6)))/6^2)
    (hh : ∀ t ∈ Ioi (1600:ℝ), 0 ≤ h t ∧ h t ≤ (1.6*D)^2 / (t^2*Real.sqrt t) * (t/6)^2 * (1/(t/6))) :
    x ≤ 1.62*D*Real.sqrt (6/80) ∧ y ≤ 1.62*D*Real.sqrt (6/80)*Real.sqrt 2/6 ∧
    z ≤ 1.6*D*Real.sqrt (2/(40*6)) := by
  refine ⟨inc_long_tail hx (by positivity) ?_, inc_long_tail hy (by positivity) ?_,
    inc_long_tail hz (by positivity) ?_⟩
  · intro t ht
    refine ⟨(hf t ht).1, (hf t ht).2.trans_eq ?_⟩
    rw [mul_pow _ (Real.sqrt (6/80)), Real.sq_sqrt (by norm_num)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro t ht
    refine ⟨(hg t ht).1, (hg t ht).2.trans_eq ?_⟩
    rw [div_pow, mul_pow _ (Real.sqrt 2), Real.sq_sqrt (by norm_num),
      mul_pow _ (Real.sqrt (6/80)), Real.sq_sqrt (by norm_num)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro t ht
    have ht' : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 1600) ht
    refine ⟨(hh t ht).1, (hh t ht).2.trans_eq ?_⟩
    rw [mul_pow _ (Real.sqrt (2/(40*6))), Real.sq_sqrt (by norm_num)]
    field_simp <;> ring

#print axioms inc_long_price

end Karman.Wake
