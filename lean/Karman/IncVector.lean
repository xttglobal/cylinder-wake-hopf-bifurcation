import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- Eliminate the second incident row. Here `b` bounds the remainder after
the first-order contribution `t * a` has been separated from that row. -/
theorem inc_vector (a b f g t u h k : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) (ht' : t < 1)
    (hu : 0 ≤ u) (hk : k = h + u*t^2/(1-t)) (hk' : k < 1)
    (ha' : a ≤ f + h*a + u*b) (hb' : b ≤ g + t^2*a + t*b) :
    let A := (f+u*g/(1-t))/(1-k)
    a ≤ A ∧ b+t*a ≤ (g+t*A)/(1-t) := by
  intro A
  have ht₀ : 0 < 1 - t := sub_pos.mpr ht'
  have hb : b ≤ (g + t^2*a)/(1-t) :=
    (le_div_iff₀ ht₀).mpr (by linarith only [hb'])
  have hrow : a ≤ f + u*g/(1-t) + k*a := by
    calc
      a ≤ f + h*a + u*b := ha'
      _ ≤ f + h*a + u*((g + t^2*a)/(1-t)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hu)
      _ = f + u*g/(1-t) + (h + u*t^2/(1-t))*a := by field_simp; ring
      _ ≤ f + u*g/(1-t) + k*a :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hk.ge ha)
  have hA : a ≤ A := (le_div_iff₀ (sub_pos.mpr hk')).mpr (by linarith only [hrow])
  refine ⟨hA, (le_div_iff₀ ht₀).mpr ?_⟩
  linarith only [hb', mul_le_mul_of_nonneg_left hA ht]

#print axioms inc_vector

end Karman.Wake
