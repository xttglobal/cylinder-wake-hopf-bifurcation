import Karman.JetData
import Karman.SchurPair

namespace Karman.Wake
open JetData

private theorem scale_pair_bound {x b a : ℝ} (hx : 0 ≤ x) (hb : x ≤ b)
    (ha : 0.0000167 < a) : x ≤ b / 0.0000167 * a := by
  have hc : (0 : ℝ) < 0.0000167 := by norm_num
  have h := mul_le_mul_of_nonneg_left ha.le (div_nonneg (hx.trans hb) hc.le)
  rw [div_mul_cancel₀ _ hc.ne'] at h
  exact hb.trans h

/-- Combine the trial pairing error with the Schur correction, then normalize
by the lower bound for the leading coefficient. -/
theorem jet_pair_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →L[ℂ] E) (U Z X Y Z' : E) (j A t : ℂ) (k : ℕ) (S D G : ℝ)
    (ha : 0.0000167 < ‖A‖) (hx : 0.088 * ‖X‖ ≤ ‖L U‖)
    (hu : ‖L U‖ ≤ direct S D G) (hz : ‖Z'‖ ≤ adjoint S D G)
    (hadj : ∀ x, inner ℂ Z (L x) = inner ℂ Z' x)
    (hy : inner ℂ Y (L (U - X)) = 0)
    (hj : j = inner ℂ (Z - Y) (L (U - X)))
    (hp : ‖inner ℂ Z (L U) - A*t‖ ≤ poly S D k + flow S D G) :
    ‖j - A*t‖ ≤ ((poly S D k + flow S D G + direct S D G * adjoint S D G / 0.088) /
      0.0000167) * ‖A‖ := by
  exact scale_pair_bound (norm_nonneg _)
    (schur_pair L U Z X Y Z' j A t 0.088 _ _ _ (by norm_num) hx hu hz hadj hy hj hp) ha

/-- Bound the adjoint pairing using the two distances to the corrected vector. -/
theorem corrected_pair_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →L[ℂ] E) (U Z : E) (t : ℂ) (S D : ℝ)
    (ha : 0.0000167 < ‖adjointLead‖) (hu : ‖L U‖ ≤ direct S D tightG)
    (hp : ‖inner ℂ Z (L U) - adjointLead*t‖ ≤ poly S D 1 + flow S D tightG) :
    ‖inner ℂ Z (L U) - adjointLead*t‖ + ‖L U‖ * (0.00004018 + 0.00003437) ≤
      correctedRatio S D * ‖adjointLead‖ := by
  unfold correctedRatio directResidual
  have hc : (0 : ℝ) ≤ 0.00004018 + 0.00003437 := by norm_num
  exact scale_pair_bound (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hc))
    (add_le_add hp (mul_le_mul_of_nonneg_right hu hc)) ha

#print axioms jet_pair_bound
#print axioms corrected_pair_bound

end Karman.Wake
