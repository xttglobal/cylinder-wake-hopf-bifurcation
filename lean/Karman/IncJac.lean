import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- Two bounds on the transverse Jacobian, for the potential and Gaussian terms. -/
theorem inc_jac (l t y : ℝ) (hl : 23.44 ≤ l) (ht : 1600 ≤ t) :
    let r := t+2*y^2/l
    let j := 2*(l*t+2*y^2)/(l*Real.sqrt (l*t+y^2))
    j ≤ 0.59 * Real.sqrt r ∧ j ≤ 0.414 * Real.sqrt r * (1+y^2/18000) := by
  intro r j
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : 0 < l*t+y^2 := by positivity
  have hj : j^2 = 4/l * (1 + y^2/(l*t+y^2)) * r := by
    unfold j r
    rw [div_pow, mul_pow l, Real.sq_sqrt hd.le]
    field_simp
    ring
  have hc : 4/l ≤ 0.414^2 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl).trans (by norm_num)
  constructor
  · have h : y^2/(l*t+y^2) ≤ 1 :=
      (div_le_one hd).2 (le_add_of_nonneg_left (mul_nonneg hl0.le ht0.le))
    apply le_of_sq_le_sq _ (by positivity)
    rw [hj, mul_pow, Real.sq_sqrt hr]
    apply mul_le_mul_of_nonneg_right _ hr
    calc
      _ ≤ 0.414^2 * (1+1) := mul_le_mul hc (add_le_add le_rfl h) (by positivity) (by positivity)
      _ ≤ 0.59^2 := by norm_num
  · have hlt : 18000 ≤ l*t :=
      le_trans (b := 23.44*1600) (by norm_num) (mul_le_mul hl ht (by norm_num) hl0.le)
    have h : y^2/(l*t+y^2) ≤ y^2/18000 :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by norm_num)
        (hlt.trans (le_add_of_nonneg_right (sq_nonneg y)))
    have hs : 1 + y^2/(l*t+y^2) ≤ (1 + y^2/18000)^2 :=
      (add_le_add le_rfl h).trans (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by decide))
    apply le_of_sq_le_sq _ (by positivity)
    rw [hj, mul_pow, mul_pow, Real.sq_sqrt hr, mul_right_comm _ r]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hc hs (by positivity) (by positivity)) hr

#print axioms inc_jac

end Karman.Wake
