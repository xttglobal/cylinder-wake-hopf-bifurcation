import Karman.DualBound

namespace Karman.Wake

/-- The projected lower bound controls both correction norms by the original
residuals of the operator and its adjoint. -/
theorem projected_price {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (u z U Z P Q : E) (hz : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      L x - inner ℂ z (L x) • z = y)
    (hg : ∀ x, inner ℂ u x = 0 → 0.088 * ‖x‖ ≤ ‖L x - inner ℂ z (L x) • z‖)
    (hp : inner ℂ u (U - P) = 0) (hl : ∃ c : ℂ, L P = c • z)
    (hq : inner ℂ z (Z - Q) = 0) (ht : ∀ x, inner ℂ u x = 0 → inner ℂ Q (L x) = 0) :
    0.088 * ‖U - P‖ ≤ ‖L U‖ ∧ 0.088 * ‖Z - Q‖ ≤ ‖ContinuousLinearMap.adjoint L Z‖ := by
  constructor
  · let x := U - P
    refine (hg x hp).trans ?_
    obtain ⟨c, hc⟩ := hl
    have hsplit : (c + inner ℂ z (L x)) • z + (L x - inner ℂ z (L x) • z) = L U := by
      rw [add_smul, add_assoc, add_comm (inner ℂ z (L x) • z), sub_add_cancel,
        ← hc, add_comm, ← map_add, show x + P = U from sub_add_cancel U P]
    have horth : inner ℂ ((c + inner ℂ z (L x)) • z) (L x - inner ℂ z (L x) • z) = 0 := by
      rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz]
      simp
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hsplit] at hsq
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq, sq, hsq]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  · apply dual_bound L u z Z (Z - Q) hz h hg hq
    simpa only [sub_sub_cancel] using ht

#print axioms projected_price

end Karman.Wake
