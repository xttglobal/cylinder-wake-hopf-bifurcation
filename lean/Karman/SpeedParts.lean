import Karman.Localization
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum

/-! # Inner and outer contributions to the speed pairing -/

namespace Karman.Wake

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Combine the two estimates before restoring the common physical scale. -/
theorem speed_pieces (W : E →L[ℂ] E) (x y : E) (a b A B : ℝ)
    (ha : a ≤ A) (hb : b ≤ B)
    (h : ∃ u v : ℂ, inner ℂ y (W x) = (LC : ℂ) * (u + v) ∧ ‖u‖ ≤ a ∧ ‖v‖ ≤ b) :
    ‖inner ℂ y (W x)‖ ≤ LC * (A + B) := by
  have hc : 0 < LC := by
    rw [LC, Rat.cast_pos]
    decide +kernel
  obtain ⟨u, v, he, hu, hv⟩ := h
  rw [he, norm_mul, Complex.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left
    ((norm_add_le u v).trans (add_le_add (hu.trans ha) (hv.trans hb))) hc.le

/-- Apply the padded coefficient comparisons in jetcheck.py:282–283 to the
two separately weighted contributions. -/
theorem speed_parts (W : E →L[ℂ] E) (x y : E) (a b A B t r : ℝ)
    (ha : a * 1.00000001 < A) (hb : b * 1.00000001 < B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : ∃ u v : ℂ, inner ℂ y (W x) = (LC : ℂ) * (u + v) ∧
      ‖u‖ ≤ a * t * 0.00000684 ∧ ‖v‖ ≤ b * r * 0.000466) :
    ‖inner ℂ y (W x)‖ ≤ LC * (A * t * 0.00000684 + B * r * 0.000466) := by
  have bound {c C w k : ℝ} (hc : c * 1.00000001 < C) (hC : 0 ≤ C)
      (hw : 0 ≤ w) (hk : 0 ≤ k) : c * w * k ≤ C * w * k := by
    have hp : (1 : ℝ) ≤ 1.00000001 := by norm_num
    have hle : c ≤ C := le_of_mul_le_mul_right
      (hc.le.trans (le_mul_of_one_le_right hC hp)) (zero_lt_one.trans_le hp)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hw) hk
  exact speed_pieces W x y _ _ _ _ (bound ha hA ht (by norm_num))
    (bound hb hB hr (by norm_num)) h

#print axioms speed_pieces
#print axioms speed_parts

end Karman.Wake
