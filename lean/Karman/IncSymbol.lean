import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- Unit-circle identity and bounds for the increment symbols at a nonzero frequency. -/
theorem inc_symbol (l x y : ℝ) (hl : 0 < l) (hk : 0 < x^2+y^2) :
    let k := x^2+y^2
    let q := Real.sqrt (k^2+l^2*x^2)
    let m := 2*x*y/k
    let c := (y^2-x^2)/k
    m^2+c^2 = 1 ∧ |m| ≤ 1 ∧ |c| ≤ 1 ∧ |l*x/q| ≤ 1 ∧ k/q ≤ 1 ∧
      |x/q| ≤ 1/l ∧ (y^2/q)^2+l^2*(x/q)^2 ≤ 1 ∧ |m| * |y| ≤ 2*|x| := by
  intro k q m c
  have hmc : m^2+c^2 = 1 := by
    unfold m c k
    field_simp
    ring
  change 0 < k at hk
  have hd : 0 < k^2+l^2*x^2 := by positivity
  have hq : 0 < q := Real.sqrt_pos.mpr hd
  have hq2 : q^2 = k^2+l^2*x^2 := Real.sq_sqrt hd.le
  have hlx : |l*x| ≤ q := by
    apply abs_le_of_sq_le_sq _ hq.le
    rw [mul_pow, hq2]
    exact le_add_of_nonneg_left (sq_nonneg k)
  have hy : y^2 ≤ k := le_add_of_nonneg_left (sq_nonneg x)
  refine ⟨hmc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sq_le_one_iff_abs_le_one, ← hmc]
    exact le_add_of_nonneg_right (sq_nonneg c)
  · rw [← sq_le_one_iff_abs_le_one, ← hmc]
    exact le_add_of_nonneg_left (sq_nonneg m)
  · rw [abs_div, abs_of_pos hq, div_le_one hq]
    exact hlx
  · apply (div_le_one hq).2
    apply le_of_sq_le_sq _ hq.le
    rw [hq2]
    exact le_add_of_nonneg_right (by positivity)
  · rw [abs_div, abs_of_pos hq, div_le_div_iff₀ hq hl, one_mul, mul_comm]
    simpa only [abs_mul, abs_of_pos hl] using hlx
  · rw [div_pow, div_pow, ← mul_div_assoc, ← add_div, div_le_one (pow_pos hq 2), hq2]
    exact add_le_add (pow_le_pow_left₀ (sq_nonneg y) hy 2) le_rfl
  · unfold m
    rw [abs_div, abs_of_pos hk, abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
      div_mul_eq_mul_div, mul_assoc (2*|x|), ← sq, sq_abs, div_le_iff₀ hk]
    exact mul_le_mul_of_nonneg_left hy (by positivity)

#print axioms inc_symbol

end Karman.Wake
