import Karman.JetRoot
import Mathlib.Tactic.Module

/-! Rescale the homogeneous and Jordan graph equations to the affine pencil. -/

namespace Karman.Wake

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem graph_scales : (LC : ℂ) ≠ 0 ∧ (T0 : ℂ) ≠ 0 := by
  have hp : 0 < LC ∧ 0 < T0 := by
    simp only [LC, T0, Rat.cast_pos]
    decide +kernel
  exact ⟨Complex.ofReal_ne_zero.mpr hp.1.ne', Complex.ofReal_ne_zero.mpr hp.2.ne'⟩

private theorem graph_identity (K N W : E →L[ℂ] E) (l : ℝ) (hl : 0 < l) (t : ℂ) (w : E) :
    (((LC : ℂ) / l) • K + (NU + SLOPE * ((l : ℂ) - LC) + T0 * t) • N + (LC : ℂ) • W) w =
      ((LC : ℂ) / l) • (K w + pencilValue l t • N w + (l : ℂ) • W w) := by
  have hl' := Complex.ofReal_ne_zero.mpr hl.ne'
  have hp : (LC : ℂ) / l * pencilValue l t = NU + SLOPE * ((l : ℂ) - LC) + T0 * t := by
    rw [pencilValue, refMu, mul_div_assoc, mul_comm _ ((l : ℂ) / LC),
      mul_assoc _ (T0 : ℂ) t, ← mul_add, ← mul_assoc, div_mul_div_cancel₀ hl',
      div_self graph_scales.1, one_mul]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_add,
    smul_smul, hp, div_mul_cancel₀ _ hl']

/-- A Jordan relation for the physical graph yields a nonzero multiple of the
derivative of the affine pencil applied to the preceding vector. -/
theorem graph_rescale (K N W : E →L[ℂ] E) (l : ℝ) (hl : 0 < l) (t : ℂ) (v w : E)
    (h : K w + pencilValue l t • N w + (l : ℂ) • W w = -N v) :
    ∃ a : ℂ, a ≠ 0 ∧
      (((LC : ℂ) / l) • K + (NU + SLOPE * ((l : ℂ) - LC) + T0 * t) • N + (LC : ℂ) • W) w =
        a • ((T0 : ℂ) • N) v := by
  obtain ⟨hc, ht⟩ := graph_scales
  refine ⟨-((LC : ℂ) / l) / T0, div_ne_zero (neg_ne_zero.mpr
    (div_ne_zero hc (Complex.ofReal_ne_zero.mpr hl.ne'))) ht, ?_⟩
  rw [graph_identity K N W l hl, h, ContinuousLinearMap.smul_apply, smul_smul,
    div_mul_cancel₀ _ ht]
  module

/-- Rescaling preserves the kernel in both directions. -/
theorem graph_homogeneous (K N W : E →L[ℂ] E) (l : ℝ) (hl : 0 < l) (t : ℂ) (w : E) :
    (((LC : ℂ) / l) • K + (NU + SLOPE * ((l : ℂ) - LC) + T0 * t) • N + (LC : ℂ) • W) w = 0 ↔
      K w + pencilValue l t • N w + (l : ℂ) • W w = 0 := by
  rw [graph_identity K N W l hl,
    smul_eq_zero_iff_right (div_ne_zero graph_scales.1 (Complex.ofReal_ne_zero.mpr hl.ne'))]

#print axioms graph_rescale
#print axioms graph_homogeneous

end Karman.Wake
