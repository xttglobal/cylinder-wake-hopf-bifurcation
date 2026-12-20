import Karman.JetPairBound
import Karman.SchurComplement

namespace Karman.Wake
open JetData

/-- Control the corrected pairing using the two-column gap and the direct
and adjoint trial residuals. -/
theorem residual_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (u z U Z X Y : E) (A t : ℂ) (k : ℕ) (S D G : ℝ)
    (ha : 0.0000167 < ‖A‖) (hn : ‖z‖ = 1)
    (hu : ‖L u‖ ≤ 0.0128) (hz : ‖ContinuousLinearMap.adjoint L z‖ ≤ 0.0054)
    (hg : ∀ v : E, inner ℂ u v = 0 → ‖v‖ = 1 →
      ∃ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 ∧ 0.090 ≤ ‖L (a • u + b • v)‖)
    (hx : inner ℂ u X = 0) (hy : inner ℂ z Y = 0) (hc : ∃ c : ℂ, L (U - X) = c • z)
    (hd : ‖L U‖ ≤ direct S D G) (he : ‖ContinuousLinearMap.adjoint L Z‖ ≤ adjoint S D G)
    (hp : ‖inner ℂ Z (L U) - A*t‖ ≤ poly S D k + flow S D G) :
    ‖inner ℂ (Z - Y) (L (U - X)) - A*t‖ ≤
      ((poly S D k + flow S D G + direct S D G * adjoint S D G / 0.088) / 0.0000167) * ‖A‖ := by
  have hX := schur_correction_bound L u z hn hu hz hg X hx U hc
  refine jet_pair_bound L U Z X Y (ContinuousLinearMap.adjoint L Z) _ A t k S D G
    ha hX hd he (fun x => (L.adjoint_inner_left x Z).symm) ?_ rfl hp
  obtain ⟨c, hc⟩ := hc
  rw [hc, inner_smul_right, inner_eq_zero_symm.mp hy, mul_zero]

#print axioms residual_pair

end Karman.Wake
