import Karman.OverlapPrice
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake

/-- Bound the two pairings in the first variation by their separate product norms. -/
theorem overlap_linear {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (z : ℂ) (p q r s : G) (a b : ℝ)
    (he : ‖z‖ = ‖inner ℂ p q + inner ℂ r s‖)
    (hq : ‖q‖ ≤ a) (hs : ‖s‖ ≤ b) :
    ‖z‖ ≤ a * ‖p‖ + b * ‖r‖ := by
  rw [he, mul_comm a, mul_comm b]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg p)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg r))))

/-- Include the force coefficient and bound it uniformly over the parameter interval. -/
theorem overlap_force {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (z : ℂ) (p q r s : G) (a b l : ℝ) (hl : l ∈ Set.Ioo 23.4639607 23.4639762)
    (he : ‖z‖ = (l/4)*‖inner ℂ p q + inner ℂ r s‖)
    (hq : ‖q‖ ≤ a) (hs : ‖s‖ ≤ b) :
    ‖z‖ ≤ Products.W * (a * ‖p‖ + b * ‖r‖) := by
  have bounds : (0 : ℝ) ≤ 23.4639607 ∧ (23.4639762 : ℝ) ≤ 23.464021 := by
    simp only [← Rat.cast_ofScientific (K := ℝ), Rat.cast_nonneg, Rat.cast_le]
    decide +kernel
  have h₀ : 0 ≤ l / 4 := div_nonneg (bounds.1.trans hl.1.le) (by norm_num)
  have hw : l / 4 ≤ Products.W :=
    div_le_div_of_nonneg_right (hl.2.le.trans bounds.2) (by norm_num)
  rw [he]
  exact mul_le_mul hw (overlap_linear _ p q r s a b rfl hq hs) (norm_nonneg _) (h₀.trans hw)

#print axioms overlap_linear
#print axioms overlap_force

end Karman.Wake
