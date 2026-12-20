import Karman.StreamLines

namespace Karman.Wake

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Agreement of projections along the reference vector also holds along the
constant term of the trial. -/
theorem trial_ref (U : ℂ → E) (u p : E) (t : ℂ)
    (h : ∃ (r : ℂ) (v w : E), ∀ x : ℂ, U x = r • u + x • v + x^2 • w)
    (hp : inner ℂ u p = inner ℂ u (U t)) :
    inner ℂ (U 0) p = inner ℂ (U 0) (U t) := by
  obtain ⟨r, v, w, hU⟩ := h
  have h₀ : U 0 = r • u := by simpa using hU 0
  rw [h₀, inner_smul_left, inner_smul_left, hp]

/-- Bound the motion of a quadratic trial by the weighted norms of its
linear and quadratic coefficients. -/
theorem trial_dist (U : ℂ → E) (t : ℂ) (v w : E)
    (h : ∀ x : ℂ, U x = U 0 + x • v + x^2 • w)
    (ht : ‖t‖ < 0.000597)
    (hcost : 0.000597 * ‖v‖ + 0.000597^2 * ‖w‖ ≤ 0.000014) :
    ‖U t - U 0‖ ≤ 0.000014 := by
  rw [h t, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans (le_trans ?_ hcost)
  rw [norm_smul, norm_smul, norm_pow]
  exact add_le_add (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht.le 2) (norm_nonneg _))

#print axioms trial_ref
#print axioms trial_dist

end Karman.Wake
