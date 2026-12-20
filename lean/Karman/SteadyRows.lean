import Karman.SteadyBox
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # From steady estimates to the box and the two rows of its comparison matrix -/

namespace Karman.Wake

open Box

/-- Bound the inner energy first, then the data and both outputs of the steady map. -/
theorem image_rows {e p a b x m : ℝ} (he : 0 ≤ e) (hp : p ≤ (Box.P : ℝ)) (ha : a ≤ (Box.A : ℝ))
    (he' : e ≤ (Box.X : ℝ) + (tP : ℝ) * p + (t0 : ℝ) * a)
    (hb : b ≤ (Ts : ℝ) * p + (Box.T0 : ℝ) * a + (rho : ℝ) + (H : ℝ) * e ^ 2)
    (hx : x ≤ (bs : ℝ) * b)
    (hm : m ≤ (C : ℝ) * ((D : ℝ) * b + (Box.D1 : ℝ) * p + (D0 : ℝ) * a +
      ((Box.q * Box.m) : ℝ) + ((DR * rhoW) : ℝ) + (K : ℝ) * e ^ 2)) :
    e ≤ innerE ∧ x ≤ boxX ∧ m ≤ boxM := by
  have htP : 0 ≤ (tP : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have ht0 : 0 ≤ (t0 : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have heE : e ≤ (E : ℝ) := by
    apply he'.trans
    simp only [E, Rat.cast_add, Rat.cast_mul]
    gcongr _ + _ * ?_ + _ * ?_
  have hTs : 0 ≤ (Ts : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have hT0 : 0 ≤ (T0 : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have hH : 0 ≤ (H : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have hbB : b ≤ (B : ℝ) := by
    apply hb.trans
    simp only [B, Rat.cast_add, Rat.cast_mul, Rat.cast_pow]
    gcongr _ * ?_ + _ * ?_ + _ + _ * ?_ ^ 2
  refine ⟨heE, hx.trans ?_, hm.trans ?_⟩
  · have hbs : 0 ≤ (bs : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    rw [boxX, X1, Rat.cast_mul]
    gcongr _ * ?_
  · have hC : 0 ≤ (C : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hD : 0 ≤ (D : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hD1 : 0 ≤ (D1 : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hD0 : 0 ≤ (D0 : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hK : 0 ≤ (K : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    simp only [boxM, M1, Rat.cast_add, Rat.cast_mul, Rat.cast_pow]
    gcongr _ * (_ * ?_ + _ * ?_ + _ * ?_ + _ + _ + _ * ?_ ^ 2)

/-- Substitute the inner and data differences and collect the two input increments. -/
theorem difference_rows {x m e b y n : ℝ}
    (he : e ≤ x + (Box.e : ℝ) * m)
    (hb : b ≤ ((T + Box.T0 * C * Box.slope) : ℝ) * m + (Box.u : ℝ) * e)
    (hy : y ≤ (Box.b : ℝ) * b)
    (hn : n ≤ (C : ℝ) * ((D : ℝ) * b + ((Box.D1 + D0 * C * Box.slope) : ℝ) * m +
      2 * (K : ℝ) * innerE * e)) :
    y ≤ Jxx * x + Jxm * m ∧ n ≤ Jmx * x + Jmm * m := by
  have hu : 0 ≤ (u : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have hb' : b ≤ (u : ℝ) * x + (v : ℝ) * m := by
    calc
      b ≤ ((T + T0 * C * slope) : ℝ) * m + (u : ℝ) * (x + (Box.e : ℝ) * m) := by
        apply hb.trans
        gcongr _ + _ * ?_
      _ = _ := by
        simp only [v, Rat.cast_add, Rat.cast_mul]
        ring
  constructor
  · have hb₀ : 0 ≤ (Box.b : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    calc
      y ≤ (Box.b : ℝ) * ((u : ℝ) * x + (v : ℝ) * m) := by
        apply hy.trans
        gcongr _ * ?_
      _ = _ := by
        simp only [Jxx, Jxm, j11, j12, Rat.cast_mul]
        ring
  · have hC : 0 ≤ (C : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hD : 0 ≤ (D : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    have hKE : 0 ≤ 2 * (K : ℝ) * innerE := by
      simp only [innerE, ← Rat.cast_ofNat (α := ℝ) 2, ← Rat.cast_mul, Rat.cast_nonneg]
      decide +kernel
    calc
      n ≤ (C : ℝ) * ((D : ℝ) * ((u : ℝ) * x + (v : ℝ) * m) +
          ((D1 + D0 * C * slope) : ℝ) * m + 2 * (K : ℝ) * innerE * (x + (Box.e : ℝ) * m)) := by
        apply hn.trans
        gcongr _ * (_ * ?_ + _ + _ * ?_)
      _ = _ := by
        simp only [Jmx, Jmm, j21, j22, innerE, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
        ring

#print axioms image_rows
#print axioms difference_rows

end Karman.Wake
