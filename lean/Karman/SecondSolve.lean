import Karman.ShiftBand
import Mathlib.Analysis.Normed.Operator.Banach

namespace Karman.Wake

/-- The second harmonic operator in physical coordinates. -/
noncomputable def secondOp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (l : ℝ) (U : E →L[ℂ] E) : E →L[ℂ] E := (↑(l / LC) : ℂ) • U

/-- Undo the normalization and solve for the second harmonic by the bounded inverse. -/
theorem second_solve {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (l : ℝ) (U : E →L[ℂ] E) (b : E) (hl : l ∈ J) (hu : Function.Bijective U) :
    U = ((↑(LC / l) : ℂ) • secondOp l U) ∧ secondOp l U ((secondOp l U).inverse b) = b := by
  have hc : 0 < LC := by
    rw [LC, Rat.cast_pos]
    decide +kernel
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  constructor
  · rw [secondOp, smul_smul, ← Complex.ofReal_mul, div_mul_div_cancel₀ hp.ne',
      div_self hc.ne', Complex.ofReal_one, one_smul]
  · have hs : (↑(l / LC) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hp hc).ne'
    have hbij : Function.Bijective (secondOp l U) := hs.isUnit.smul_bijective.comp hu
    have hi : (secondOp l U).IsInvertible :=
      ⟨ContinuousLinearEquiv.ofBijective (secondOp l U)
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
    exact hi.self_apply_inverse b

#print axioms second_solve

end Karman.Wake
