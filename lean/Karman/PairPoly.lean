import Karman.PairData

/-! # Error bound for the full direct pairing polynomial -/

noncomputable section
namespace Karman.Wake
open JetData

/-- Retaining all model coefficients leaves only their allowances and the flow error. -/
theorem pair_poly (s t y : ℂ) (hs : ‖s‖ ≤ 0.028) (ht : ‖t‖ ≤ 1)
    (p : ℕ → ℕ → ℂ)
    (he : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖p i j - pairing 0 i j‖ ≤ allowance 0 i j)
    (hr : ‖y - (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
      p i j * monoC s t i * monoC s t j)‖ ≤ flow 0.028 1 0.00000001437) :
    ‖y - pairModel s t‖ ≤ poly 0.028 1 0 - pairDiscard + flow 0.028 1 0.00000001437 := by
  rw [add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hr ?_)
  unfold pairModel poly pairDiscard
  simp only [← Finset.sum_sub_distrib]
  apply norm_sum_le_of_le
  intro i hi
  apply norm_sum_le_of_le
  intro j hj
  have hmodel (a : ℂ) : a * s ^ pairN i j * t ^ pairK i j =
      a * monoC s t i * monoC s t j := by
    simp only [pairN, pairK, monoC, pow_add]
    ac_rfl
  have hweight (a : ℝ) : a * (0.028 : ℝ) ^ pairN i j =
      a * mon 0.028 1 i * mon 0.028 1 j := by
    simp only [pairN, mon, pow_add, one_pow, mul_one, mul_assoc]
  rw [hmodel, ← sub_mul, ← sub_mul, hweight, add_mul _ _ (mon 0.028 1 i),
    add_mul _ _ (mon 0.028 1 j), add_sub_cancel_left]
  have mulBound {x y : ℂ} {X Y : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) :
      ‖x * y‖ ≤ X * Y := by
    rw [Complex.norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  exact mulBound (mulBound (he i hi j hj) (norm_monoC_le hs ht i)) (norm_monoC_le hs ht j)

#print axioms pair_poly

end Karman.Wake
