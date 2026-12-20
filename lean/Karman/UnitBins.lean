import Karman.JetPoly

/-! # Bounds for grouped coefficients and jet errors on the unit bidisc -/

namespace Karman.Wake.JetData

private theorem mul_unit_le (x y : ℂ) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ ‖x‖ := by
  rw [Complex.norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hy

/-- Removing the linear term leaves only the other grouped coefficients. -/
theorem unit_bins (s t : ℂ) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (A : ℕ × ℕ → ℂ) (C : Finset (ℕ × ℕ)) (h : (0, 1) ∈ C) :
    ‖(∑ b ∈ C, A b * s ^ b.1 * t ^ b.2) - A (0, 1) * t‖ ≤
      ∑ b ∈ C.erase (0, 1), ‖A b‖ := by
  rw [← Finset.sum_erase_add C (fun b => A b * s ^ b.1 * t ^ b.2) h]
  simp only [pow_zero, mul_one, pow_one, add_sub_cancel_right]
  apply norm_sum_le_of_le
  intro b _
  have hs' : ‖s ^ b.1‖ ≤ 1 := by
    rw [Complex.norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hs
  have ht' : ‖t ^ b.2‖ ≤ 1 := by
    rw [Complex.norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ht
  exact (mul_unit_le _ _ ht').trans (mul_unit_le _ _ hs')

/-- Coefficient errors add without amplification on the unit bidisc. -/
theorem unit_jets_error (s t : ℂ) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (a p : ℕ → ℕ → ℂ) (e : ℕ → ℕ → ℝ)
    (he : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6, ‖a i j - p i j‖ ≤ e i j) :
    ‖(∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6, a i j * monoC s t i * monoC s t j) -
      (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6, p i j * monoC s t i * monoC s t j)‖ ≤
      ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6, e i j := by
  have hm (i : ℕ) : ‖monoC s t i‖ ≤ 1 := by
    simpa [mon] using norm_monoC_le hs ht i
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  apply norm_sum_le_of_le
  intro i hi
  apply norm_sum_le_of_le
  intro j hj
  exact (mul_unit_le _ _ (hm j)).trans ((mul_unit_le _ _ (hm i)).trans (he i hi j hj))

#print axioms unit_bins
#print axioms unit_jets_error

end Karman.Wake.JetData
