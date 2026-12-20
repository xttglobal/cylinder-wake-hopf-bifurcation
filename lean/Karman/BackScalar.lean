import Karman.CorrectedAt

namespace Karman.Wake

/-- A nontrivial kernel forces the scalar reduction to vanish wherever
the projected equation has a unique solution on the right complement. -/
theorem back_scalar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : StreamPencil E) (t : ℂ) (hz : ‖A.z‖ = 1)
    (h : ∀ y, inner ℂ A.z y = 0 → ∃! x, inner ℂ A.u x = 0 ∧
      A.op t x - inner ℂ A.z (A.op t x) • A.z = y)
    (hk : ∃ x : E, x ≠ 0 ∧ A.op t x = 0) : A.scalar t = 0 := by
  have hline (v : E) (hv : inner ℂ A.u v = 0) (c : ℂ) (hc : A.op t v = c • A.z) :
      v = 0 := by
    refine (h 0 (by simp)).unique ⟨hv, ?_⟩ (by simp)
    simp [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hz]
  obtain ⟨x, hx, hkx⟩ := hk
  have hu : inner ℂ A.u x ≠ 0 := fun he => hx (hline x he 0 (by rw [hkx, zero_smul]))
  have hp : ∃ c : ℂ, A.op t (A.primal t) = c • A.z :=
    (corrected_at (A.op t) A.u A.z (A.U t) hz h).2
  obtain ⟨c, hc⟩ := hp
  have he := hline (A.primal t - (inner ℂ A.u (A.primal t) / inner ℂ A.u x) • x)
    (by rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hu, sub_self])
    c (by rw [map_sub, map_smul, hkx, smul_zero, sub_zero, hc])
  rw [StreamPencil.scalar, sub_eq_zero.mp he, map_smul, hkx, smul_zero, inner_zero_right]

#print axioms back_scalar

end Karman.Wake
