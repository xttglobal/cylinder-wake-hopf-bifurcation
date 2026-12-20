import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- The squared mass comparison and its absolute error bound enclose the first mode's norm. -/
theorem mass_radius (val total x : ℝ)
    (h : 1.803 ^ 2 < val - 0.00000001 * total ∧ val + 0.00000001 * total < 1.804 ^ 2)
    (hx : 0 ≤ x) (he : |x ^ 2 - val| ≤ 0.00000001 * total) :
    x ∈ Set.Ioo 1.803 1.804 := by
  obtain ⟨hi, lo⟩ := abs_sub_le_iff.mp he
  constructor
  · exact (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1.803) hx).mp (h.1.trans_le (sub_le_comm.mp lo))
  · exact (sq_lt_sq₀ hx (by norm_num : (0 : ℝ) ≤ 1.804)).mp
      ((sub_le_iff_le_add'.mp hi).trans_lt h.2)

#print axioms mass_radius

end Karman.Wake
