import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- The rotation in the primal form has real part one. Its norm bounds the
loss from a complex error in the diagonal form by `D * ε`. -/
theorem joint_rot {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (L : E →L[ℂ] E) (Λ : E →L[ℂ] F) (d : ℂ) (δ γ c D ε c₀ : ℝ)
    (hd : d = 1 - (δ : ℂ) * Complex.I) (hD : 0 < D) (hb : 1 + δ^2 < D^2)
    (he : 0 ≤ ε) (hc : c₀ - γ - D * ε > c)
    (h : ∀ w, ∃ z : ℂ, ‖z‖ ≤ ε * ‖w‖^2 ∧
       (c₀ - γ) * ‖w‖^2 ≤ (d * (inner ℂ w (L w) + z)).re + ‖Λ w‖^2) :
    d ≠ 0 ∧ ‖d‖ ≤ D ∧ ∀ w, c * ‖w‖^2 ≤ (d * inner ℂ w (L w)).re + ‖Λ w‖^2 := by
  have hre : d.re = 1 := by simp [hd]
  have hnorm : ‖d‖ ≤ D := by
    apply (sq_le_sq₀ (norm_nonneg _) hD.le).mp
    refine le_trans ?_ hb.le
    rw [Complex.sq_norm, Complex.normSq_apply, hd]
    simp [pow_two]
  refine ⟨?_, hnorm, ?_⟩
  · intro hzero
    simp [hzero] at hre
  intro w
  obtain ⟨z, hz, hw⟩ := h w
  have herr : (d * z).re ≤ D * ε * ‖w‖^2 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, mul_assoc D]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hnorm (mul_nonneg he (sq_nonneg _)))
  rw [mul_add, Complex.add_re] at hw
  linarith only [hw, herr, mul_le_mul_of_nonneg_right hc.le (sq_nonneg ‖w‖)]

#print axioms joint_rot

end Karman.Wake
