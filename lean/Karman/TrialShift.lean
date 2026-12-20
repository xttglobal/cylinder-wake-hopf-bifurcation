import Karman.TrialRef

namespace Karman.Wake

/-- Bound the motion in the second parameter separately, then include the
shift from the reference parameter and the compression error. -/
theorem trial_shift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℕ → E) (a : ℕ → ℝ) (W : E) (s s₀ t : ℂ) (S T d comp : ℝ)
    (hv : ∀ j, j < 6 → ‖v j‖ ≤ a j)
    (hs : ‖s‖ ≤ S) (h₀ : ‖s₀‖ ≤ S) (ht : ‖t‖ ≤ T) (hd : ‖s-s₀‖ ≤ d)
    (hw : ‖(v 0 + s₀ • v 1 + s₀^2 • v 3) - W‖ ≤ comp) :
    let u := v 0 + s • v 1 + s^2 • v 3
    let U := u + t • (v 2 + s • v 4) + t^2 • v 5
    ‖U - u‖ ≤ T * (a 2 + S*a 4 + T*a 5) ∧
    ‖U - W‖ ≤ d * (a 1 + 2*S*a 3) + T * (a 2 + S*a 4 + T*a 5) + comp := by
  intro u U
  have scale {z : ℂ} {x : E} {Z X : ℝ} (hz : ‖z‖ ≤ Z) (hx : ‖x‖ ≤ X) :
      ‖z • x‖ ≤ Z * X := by
    rw [norm_smul]
    exact mul_le_mul hz hx (norm_nonneg _) ((norm_nonneg _).trans hz)
  have hmove : ‖U - u‖ ≤ T * (a 2 + S*a 4 + T*a 5) := by
    unfold U
    rw [add_assoc u, add_sub_cancel_left, pow_two t, mul_smul, ← smul_add]
    refine scale ht ((norm_add_le _ _).trans (add_le_add ?_ (scale ht (hv 5 (by decide)))))
    exact (norm_add_le _ _).trans (add_le_add (hv 2 (by decide)) (scale hs (hv 4 (by decide))))
  let u₀ := v 0 + s₀ • v 1 + s₀^2 • v 3
  have hshift : ‖u - u₀‖ ≤ d * (a 1 + 2*S*a 3) := by
    unfold u u₀
    rw [add_sub_add_comm, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul,
      sq_sub_sq, mul_comm (s + s₀), mul_smul, ← smul_add]
    have hsum : ‖s + s₀‖ ≤ 2 * S := by
      rw [two_mul]
      exact (norm_add_le _ _).trans (add_le_add hs h₀)
    exact scale hd ((norm_add_le _ _).trans
      (add_le_add (hv 1 (by decide)) (scale hsum (hv 3 (by decide)))))
  refine ⟨hmove, (norm_sub_le_norm_sub_add_norm_sub U u₀ W).trans (add_le_add ?_ hw)⟩
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub U u u₀).trans (add_le_add hmove hshift)

#print axioms trial_shift

end Karman.Wake
