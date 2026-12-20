import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake

/-- Error of the adjoint-corrected second harmonic response under simultaneous
changes of the forcing and output. The two changes acting on the trials keep
their exact pairings, so only the remaining product needs the inverse bound. -/
theorem second_response {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (b L h h₀ d₀ q db dL : E) (R S M : ℝ)
    (adj : ∀ x, inner ℂ q x = inner ℂ L x - inner ℂ d₀ (T x))
    (exactSol : T h = b + db) (inv : ∀ x, ‖x‖ ≤ M * ‖T x‖)
    (hm : 0 ≤ M) (hr : ‖db‖ ≤ R) (hs : ‖dL‖ ≤ S) :
    let r := b - T h₀
    ‖inner ℂ (L + dL) h - (inner ℂ L h₀ + inner ℂ d₀ r)‖ ≤
      ‖inner ℂ d₀ db‖ + ‖inner ℂ dL h₀‖ +
        M * (‖r‖ * ‖q‖ + R * (S + ‖q‖) + S * ‖r‖) := by
  intro r
  have hT : T (h - h₀) = r + db := by
    rw [map_sub, exactSol, add_sub_right_comm]
  have herror : inner ℂ (L + dL) h - (inner ℂ L h₀ + inner ℂ d₀ r) =
      (inner ℂ d₀ db + inner ℂ dL h₀) + inner ℂ (q + dL) (h - h₀) := by
    rw [inner_add_left, inner_add_left, adj, hT, inner_add_right,
      inner_sub_right L h h₀, inner_sub_right dL h h₀]
    ring
  have hprimal : ‖h - h₀‖ ≤ M * (‖r‖ + R) := by
    refine (inv _).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [hT]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hr)
  have hdual : ‖q + dL‖ ≤ ‖q‖ + S :=
    (norm_add_le _ _).trans (add_le_add le_rfl hs)
  rw [herror]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
  calc
    _ ≤ ‖q + dL‖ * ‖h - h₀‖ := norm_inner_le_norm _ _
    _ ≤ (‖q‖ + S) * (M * (‖r‖ + R)) :=
      mul_le_mul hdual hprimal (norm_nonneg _) ((norm_nonneg _).trans hdual)
    _ = _ := by ring

#print axioms second_response

end Karman.Wake
