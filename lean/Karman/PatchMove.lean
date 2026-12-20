import Karman.JetPoly
import Karman.TrialShift

namespace Karman.Wake

open JetData

/-- Transport the reference error across the parameter patch and include the
scaled remainder of the six-term expansion. -/
theorem patch_move {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℕ → E) (a : ℕ → ℝ) (W : E) (s s₀ t κ : ℂ) (S T d D f m : ℝ)
    (hv : ∀ j, j < 6 → ‖v j‖ ≤ a j)
    (hs : ‖s‖ ≤ S) (h₀ : ‖s₀‖ ≤ S) (ht : ‖t‖ ≤ T) (hd : ‖s-s₀‖ ≤ d)
    (hw : ‖κ • (v 0 + s₀ • v 1 + s₀^2 • v 3) - W‖ ≤ D)
    (hk : ‖κ‖ ≤ m)
    (e : E) (he : ‖e‖ ≤ f) :
    ‖κ • ((∑ j ∈ Finset.range 6, monoC s t j • v j) + e) - W‖ ≤
      D + m * (f + (d * (a 1 + 2*S*a 3) + T * (a 2 + S*a 4 + T*a 5))) := by
  let u₀ := v 0 + s₀ • v 1 + s₀^2 • v 3
  let U := v 0 + s • v 1 + s^2 • v 3 + t • (v 2 + s • v 4) + t^2 • v 5
  have hsum : (∑ j ∈ Finset.range 6, monoC s t j • v j) = U := by
    simp [U, Finset.sum_range_succ, monoC, degree, smul_add, smul_smul, mul_comm t s]
    simp only [← add_assoc]
    rw [add_right_comm _ (t • v 2) (s ^ 2 • v 3)]
  have hshift := (trial_shift v a u₀ s s₀ t S T d 0 hv hs h₀ ht hd (by simp [u₀])).2
  rw [add_zero] at hshift
  rw [hsum, add_comm D]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (κ • u₀) W).trans (add_le_add ?_ hw)
  rw [← smul_sub, add_comm U e, add_sub_assoc, norm_smul]
  exact mul_le_mul hk ((norm_add_le _ _).trans (add_le_add he hshift))
    (norm_nonneg _) ((norm_nonneg _).trans hk)

#print axioms patch_move

end Karman.Wake
