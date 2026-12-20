import Karman.SteadyRows

/-! # Difference estimates for the two source classes in the steady iteration -/

namespace Karman.Wake

open Box

/-- Apply the source bounds and the two inner energy bounds to obtain the
energy, data and observation estimates used in `difference_rows`. -/
theorem delta_prices {x m a p g r w s t : ℝ} (ha : 0 ≤ a)
    (hp : p ≤ m) (hg : g ≤ (C : ℝ) * ((slope : ℝ) * m))
    (hs : s ≤ innerE) (ht : t ≤ innerE)
    (he : a ≤ x + (tP : ℝ) * p + (t0 : ℝ) * g)
    (hr : r ≤ (T : ℝ) * p + (Box.T0 : ℝ) * g + (H : ℝ) * (s + t) * a)
    (hw : w ≤ (D : ℝ) * r + (Box.D1 : ℝ) * p + (D0 : ℝ) * g + (K : ℝ) * (s + t) * a) :
    a ≤ x + (Box.e : ℝ) * m ∧
    r ≤ ((T + Box.T0 * C * slope) : ℝ) * m + (Box.u : ℝ) * a ∧
    w ≤ (D : ℝ) * r + ((Box.D1 + D0 * C * slope) : ℝ) * m + 2 * (K : ℝ) * innerE * a := by
  refine ⟨he.trans ?_, hr.trans ?_, hw.trans ?_⟩
  · have htP : 0 ≤ (tP : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have ht0 : 0 ≤ (t0 : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    calc
      _ ≤ x + (tP : ℝ) * m + (t0 : ℝ) * ((C : ℝ) * ((slope : ℝ) * m)) := by
        gcongr _ + _ * ?_ + _ * ?_
      _ = _ := by
        simp only [Box.e, Rat.cast_add, Rat.cast_mul]
        ring
  · have hT : 0 ≤ (T : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hT0 : 0 ≤ (Box.T0 : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hH : 0 ≤ (H : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    calc
      _ ≤ (T : ℝ) * m + (Box.T0 : ℝ) * ((C : ℝ) * ((slope : ℝ) * m)) +
          (H : ℝ) * (innerE + innerE) * a := by
        gcongr _ * ?_ + _ * ?_ + _ * (?_ + ?_) * _
      _ = _ := by
        simp only [Box.u, innerE, Rat.cast_mul, Rat.cast_ofNat]
        ring
  · have hD1 : 0 ≤ (Box.D1 : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hD0 : 0 ≤ (D0 : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hK : 0 ≤ (K : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    calc
      _ ≤ (D : ℝ) * r + (Box.D1 : ℝ) * m + (D0 : ℝ) * ((C : ℝ) * ((slope : ℝ) * m)) +
          (K : ℝ) * (innerE + innerE) * a := by
        gcongr _ + _ * ?_ + _ * ?_ + _ * (?_ + ?_) * _
      _ = _ := by
        ring

#print axioms delta_prices

end Karman.Wake
