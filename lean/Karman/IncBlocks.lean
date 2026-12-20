import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Uniform bounds for the incident rows, retaining the direct estimate
on the composition of the two off-diagonal blocks. -/
theorem inc_blocks {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B C F G : E →L[ℝ] E) (l D H J : ℝ)
    (hl : 0 ≤ l) (hl' : l ≤ 23.49) (hd : D < 0.08)
    (hh : H + 0.08 < 1.01) (hj : J + 0.08 < 0.255)
    (hb : ‖B‖ ≤ 2*0.052 + 0.26*l*0.040)
    (hc : ‖C‖ ≤ 2*0.00016 + l*(H+D))
    (he : ‖C.comp F‖ ≤ 2*0.00016*(0.052+0.00016) + l*(0.052*(J+D)+0.00016*(H+D)))
    (hf : ‖F‖ ≤ 0.052+0.00016) (hg : ‖G‖ ≤ 0.052+0.00016) :
    ‖B‖ ≤ 2*0.052 + 23.49*0.26*0.040 ∧ ‖C‖ ≤ 2*0.00016 + 23.49*1.01 ∧
    ‖C.comp F‖ ≤ 2*0.00016*(0.052+0.00016) + 23.49*(0.052*0.255+0.00016*1.01) ∧
    ‖F‖ ≤ 0.052+0.00016 ∧ ‖G‖ ≤ 0.052+0.00016 := by
  have hH : H + D ≤ 1.01 := le_trans (add_le_add le_rfl hd.le) hh.le
  have hJ : J + D ≤ 0.255 := le_trans (add_le_add le_rfl hd.le) hj.le
  have scale {x y : ℝ} (h : x ≤ y) (hy : 0 ≤ y) : l*x ≤ 23.49*y :=
    (mul_le_mul_of_nonneg_left h hl).trans (mul_le_mul_of_nonneg_right hl' hy)
  refine ⟨hb.trans (add_le_add le_rfl ?_), hc.trans (add_le_add le_rfl ?_),
    he.trans (add_le_add le_rfl ?_), hf, hg⟩
  · rw [mul_comm (0.26 : ℝ) l]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl' (by norm_num)) (by norm_num)
  · exact scale hH (by norm_num)
  · apply scale _ (by norm_num)
    exact add_le_add (mul_le_mul_of_nonneg_left hJ (by norm_num))
      (mul_le_mul_of_nonneg_left hH (by norm_num))

#print axioms inc_blocks

end Karman.Wake
