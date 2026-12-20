import Karman.CheckTrial

namespace Karman.Wake

open JetData

/-- On the wide axis, the terms containing `t` vanish, so the lower bound
only uses the two nonconstant coefficients in `s`. -/
theorem wide_axis {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (V : ℕ → E) (s : ℂ) (U : ℂ → E) (hs : ‖s‖ ≤ 1)
    (hv : ∀ i ∈ Finset.range 6, ‖V i‖ ≤ checkV k i) (hb : checkBase k ≤ ‖V 0‖)
    (hu : ∀ t : ℂ, U t = ∑ i ∈ Finset.range 6, monoC s t i • V i) :
    checkLow k ≤ ‖U 0‖ := by
  have hzero : U 0 = V 0 + (s • V 1 + s ^ 2 • V 3) := by
    rw [hu 0]
    simp [Finset.sum_range_succ, monoC, degree, add_assoc]
  have hscale (i : ℕ) (hi : i ∈ Finset.range 6) (n : ℕ) :
      ‖s ^ n • V i‖ ≤ checkV k i := by
    rw [norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)).trans
      (hv i hi)
  have h₁ : ‖s • V 1‖ ≤ checkV k 1 := by simpa using hscale 1 (by decide) 1
  have hrest := (norm_add_le _ _).trans (add_le_add h₁ (hscale 3 (by decide) 2))
  rw [hzero, checkLow]
  exact (sub_le_sub hb hrest).trans (norm_sub_le_norm_add _ _)

#print axioms wide_axis

end Karman.Wake
