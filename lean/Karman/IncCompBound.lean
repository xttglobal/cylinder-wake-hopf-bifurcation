import Mathlib.Analysis.Normed.Operator.Basic

namespace Karman.Wake

open ContinuousLinearMap

/-- Direct estimate for the off-diagonal product. Commuting the multipliers
inside `F` exposes `RW.comp M` while leaving the factors `W` and `Z` in place. -/
theorem inc_comp_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T RW W Z N M P F C : E →L[ℝ] E) (l H J : ℝ)
    (hl : 0 ≤ l) (hw : ‖W‖ ≤ 0.052) (hz : ‖Z‖ ≤ 0.00016)
    (ht : ‖T‖ ≤ 2) (hn : ‖N‖ ≤ 1) (hp : ‖P‖ ≤ 1)
    (hmn : M.comp N = N.comp M) (hpn : P.comp N = N.comp P)
    (hr : ‖RW‖ ≤ H) (hj : ‖RW.comp M‖ ≤ J)
    (hf : ‖F‖ ≤ 0.052 + 0.00016)
    (hF : F = -(N.comp (M.comp W + P.comp Z)))
    (hC : C = -(T.comp Z) + l • RW) :
    ‖C.comp F‖ ≤ 2*0.00016*(0.052+0.00016) + l*(0.052*J+0.00016*H) := by
  have prod {A B : E →L[ℝ] E} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
      ‖A.comp B‖ ≤ a*b :=
    (A.opNorm_comp_le B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have term {A B : E →L[ℝ] E} {a b : ℝ} (comm : A.comp N = N.comp A)
      (ha : ‖RW.comp A‖ ≤ a) (hb : ‖B‖ ≤ b) :
      ‖RW.comp (N.comp (A.comp B))‖ ≤ b*a := by
    rw [← comp_assoc N A B, ← comm, comp_assoc A N B, ← comp_assoc RW A, mul_comm b a]
    exact prod ha ((prod hn hb).trans_eq (one_mul b))
  have hRP : ‖RW.comp P‖ ≤ H := (prod hr hp).trans_eq (mul_one H)
  have hRF : ‖RW.comp F‖ ≤ 0.052*J + 0.00016*H := by
    rw [hF, comp_neg, norm_neg, comp_add N, comp_add RW]
    exact (norm_add_le _ _).trans (add_le_add (term hmn hj hw) (term hpn hRP hz))
  rw [hC, add_comp, neg_comp, smul_comp]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact prod (prod ht hz) hf
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left hRF hl

#print axioms inc_comp_bound

end Karman.Wake
