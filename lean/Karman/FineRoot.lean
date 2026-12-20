import Karman.Localization
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- At the crossing the left null vector cancels the exact residual pairing.
Both adjoint errors are measured from the same fixed field. -/
theorem fine_root {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (LU Z Zs z : E) (A t : ℂ) (hm : 0 < ‖A‖)
    (hz : inner ℂ z LU = 0)
    (hprior : ‖Z - Zs‖ < 0.00004018) (hadj : ‖z - Zs‖ < 0.00003437)
    (hcomp : ‖inner ℂ Z LU - A*t‖ + ‖LU‖ * (0.00004018 + 0.00003437) < 0.000597 * ‖A‖) :
    ‖t‖ < 0.000597 := by
  have hdist : ‖Z - z‖ ≤ 0.00004018 + 0.00003437 := by
    refine (norm_sub_le_norm_sub_add_norm_sub Z Zs z).trans ?_
    rw [norm_sub_rev Zs z]
    exact add_le_add hprior.le hadj.le
  have hpair : ‖inner ℂ Z LU‖ ≤ ‖LU‖ * (0.00004018 + 0.00003437) := by
    calc
      _ = ‖inner ℂ (Z - z) LU‖ := by rw [inner_sub_left, hz, sub_zero]
      _ ≤ ‖Z - z‖ * ‖LU‖ := norm_inner_le_norm _ _
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
  apply (mul_lt_mul_iff_left₀ hm).mp
  rw [mul_comm ‖t‖, ← norm_mul]
  calc
    _ = ‖inner ℂ Z LU - (inner ℂ Z LU - A*t)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖inner ℂ Z LU‖ + ‖inner ℂ Z LU - A*t‖ := norm_sub_le _ _
    _ < _ := by rw [add_comm]; exact (add_le_add le_rfl hpair).trans_lt hcomp

/-- Expand both vectors around the fixed fields, retaining the product of
the two perturbations in the relative pairing error. -/
theorem relative_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p z p₀ z₀ : E) (D : ℂ) (hd : 0 < ‖D‖)
    (h : ‖inner ℂ z₀ p₀ - D‖ + ‖z-z₀‖*‖p₀‖ + ‖z₀‖*‖p-p₀‖ +
      ‖z-z₀‖*‖p-p₀‖ < 0.00602*‖D‖) : ‖inner ℂ z p / D - 1‖ < 0.00602 := by
  have hexp : inner ℂ z p - D = (inner ℂ z₀ p₀ - D) + inner ℂ (z-z₀) p₀ +
      inner ℂ z₀ (p-p₀) + inner ℂ (z-z₀) (p-p₀) := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [div_sub_one (norm_pos_iff.mp hd), Complex.norm_div, div_lt_iff₀ hd, hexp]
  refine lt_of_le_of_lt ?_ h
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_inner_le_norm _ _))
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_inner_le_norm _ _))
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_inner_le_norm _ _))

#print axioms fine_root
#print axioms relative_pair

end Karman.Wake
