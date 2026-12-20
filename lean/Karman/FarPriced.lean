import Karman.ImplicitFar
import Karman.SteadyBox

namespace Karman.Wake

/-- A uniform bound on the five weighted forcing rows gives the far-field
bound with the steady box feedback factor. -/
theorem far_priced {D W : ℝ} (hD : 0 ≤ D)
    (d u q β : Fin 5 → ℝ) (hd : ∀ i, d i ≤ D) (ha : ∃ i, d i = D)
    (hb : ∀ i, 0 < β i) (hs : ∀ i, 1 / (Box.C : ℝ) ≤ β i * (1 - q i))
    (h : ∀ i, d i ≤ u i + q i * D) (hw : ∀ i, β i * u i ≤ W) :
    D ≤ (Box.C : ℝ) * W := by
  have hC : 0 < (Box.C : ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  obtain ⟨i, hi⟩ := far_rows hC hd ha hb hs hD h
  exact hi.trans (mul_le_mul_of_nonneg_left (hw i) hC.le)

/-- The disjoint and annular source bounds increase with the far radius
up to the two prices used in the steady box. -/
theorem annulus_size {a p m : ℝ} (hm : 0 ≤ m) (hb : m ≤ (Box.M : ℝ))
    (hp : p ≤ m + (Box.m : ℝ))
    (ha : a ≤ (Box.C : ℝ) * ((Box.ma : ℝ) + m ^ 2 / (Box.kappaA : ℝ))) :
    p ≤ (Box.P : ℝ) ∧ a ≤ (Box.A : ℝ) := by
  have hC : 0 < (Box.C : ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  have hk : 0 < (Box.kappaA : ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  constructor
  · rw [Box.P, Rat.cast_add]
    exact hp.trans (add_le_add hb le_rfl)
  · refine ha.trans ?_
    simp only [Box.A, Rat.cast_mul, Rat.cast_add, Rat.cast_div, pow_two]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_self_le_mul_self hm hb) hk.le)) hC.le

#print axioms far_priced
#print axioms annulus_size

end Karman.Wake
