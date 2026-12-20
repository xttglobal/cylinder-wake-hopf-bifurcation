import Karman.CorrectedAt

namespace Karman.Wake

/-- A null vector transverse to the projected domain forces the corrected
adjoint residual to vanish, without changing the correction bound. -/
theorem null_adjust {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (u z P Z : E) (hun : ‖u‖ = 1) (hzn : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      L x - inner ℂ z (L x) • z = y)
    (hg : ∀ x, inner ℂ u x = 0 → 0.088 * ‖x‖ ≤ ‖L x - inner ℂ z (L x) • z‖)
    (hp : L P = 0) (ht : inner ℂ u P ≠ 0) :
    ∃ Q : E, (∀ x, inner ℂ Q (L x) = 0) ∧ inner ℂ z (Z - Q) = 0 ∧
      0.088 * ‖Q - Z‖ ≤ ‖ContinuousLinearMap.adjoint L Z‖ := by
  let Q := corrected (ContinuousLinearMap.adjoint L) z u Z
  obtain ⟨hq, c, hc⟩ := corrected_at (ContinuousLinearMap.adjoint L) z u Z hun
    (dual_onto L u z hun hzn h)
  have hv : inner ℂ (c • u) P = 0 := by
    rw [← hc, L.adjoint_inner_left, hp, inner_zero_right]
  rw [inner_smul_left] at hv
  have hc0 := (mul_eq_zero.mp hv).resolve_right ht
  have hann (x : E) : inner ℂ Q (L x) = 0 := by
    rw [← L.adjoint_inner_left, show ContinuousLinearMap.adjoint L Q = c • u from hc,
      inner_smul_left, hc0, zero_mul]
  refine ⟨Q, hann, hq, ?_⟩
  rw [norm_sub_rev Q Z]
  exact (projected_price L u z P Z P Q hzn h hg (by simp)
    ⟨0, by rw [hp, zero_smul]⟩ hq (fun x _ => hann x)).2

#print axioms null_adjust

end Karman.Wake
