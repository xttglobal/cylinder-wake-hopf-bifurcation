import Mathlib.Analysis.Normed.Operator.Basic

namespace Karman.Wake

/-- Bounds on the four incident blocks. Only the weighted operators `RW`
and `RZ` need to be bounded, since the bare multiplier may be singular. -/
theorem inc_first_blocks {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T RW RZ W Z N M P B C F G : E →L[ℝ] E) (l L H : ℝ)
    (hl : 0 ≤ l) (hw : ‖W‖ ≤ 0.052) (hz : ‖Z‖ ≤ 0.00016)
    (ht : ‖T‖ ≤ 2) (hn : ‖N‖ ≤ 1) (hp : ‖P‖ ≤ 1) (hm : ‖M‖ ≤ 1)
    (hr : ‖RW‖ ≤ H) (hrz : ‖RZ‖ ≤ 0.26*L)
    (hB : B = T.comp W + l • RZ)
    (hC : C = -(T.comp Z) + l • RW)
    (hF : F = -(N.comp (M.comp W + P.comp Z)))
    (hG : G = -(N.comp (-(M.comp Z) + P.comp W))) :
    ‖B‖ ≤ 2*0.052 + 0.26*l*L ∧ ‖C‖ ≤ 2*0.00016 + l*H ∧
    ‖F‖ ≤ 0.052+0.00016 ∧ ‖G‖ ≤ 0.052+0.00016 := by
  have comp_bound {A D : E →L[ℝ] E} {a d : ℝ} (ha : ‖A‖ ≤ a) (hd : ‖D‖ ≤ d) :
      ‖A.comp D‖ ≤ a*d :=
    (A.opNorm_comp_le D).trans (mul_le_mul ha hd (norm_nonneg _) ((norm_nonneg _).trans ha))
  have contract {A D : E →L[ℝ] E} {d : ℝ} (ha : ‖A‖ ≤ 1) (hd : ‖D‖ ≤ d) :
      ‖A.comp D‖ ≤ d := by
    simpa only [one_mul] using comp_bound ha hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB]
    refine norm_add_le_of_le (comp_bound ht hw) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl, mul_comm (0.26 : ℝ) l, mul_assoc l]
    exact mul_le_mul_of_nonneg_left hrz hl
  · rw [hC]
    refine norm_add_le_of_le ?_ ?_
    · rw [norm_neg]
      exact comp_bound ht hz
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left hr hl
  · rw [hF, norm_neg]
    exact contract hn (norm_add_le_of_le (contract hm hw) (contract hp hz))
  · rw [hG, norm_neg, add_comm (0.052 : ℝ)]
    refine contract hn (norm_add_le_of_le ?_ (contract hp hw))
    rw [norm_neg]
    exact contract hm hz

#print axioms inc_first_blocks

end Karman.Wake
