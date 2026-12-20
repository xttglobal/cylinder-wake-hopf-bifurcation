import Karman.SchurComplement

namespace Karman.Wake

/-- On the orthogonal complement of the right trial vector, the only vector
whose image lies on the left trial line is zero. This includes the kernel. -/
theorem schur_ortho {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (u z : E) (hn : ‖z‖ = 1)
    (hu : ‖L u‖ ≤ 0.0128) (hz : ‖ContinuousLinearMap.adjoint L z‖ ≤ 0.0054)
    (hg : ∀ v : E, inner ℂ u v = 0 → ‖v‖ = 1 →
      ∃ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 ∧ 0.090 ≤ ‖L (a • u + b • v)‖) :
    (∀ x, inner ℂ u x = 0 → L x = 0 → x = 0) ∧
    (∀ x, inner ℂ u x = 0 → (∃ c : ℂ, L x = c • z) → x = 0) := by
  have hline : ∀ x, inner ℂ u x = 0 → (∃ c : ℂ, L x = c • z) → x = 0 := by
    rintro x hx ⟨c, hc⟩
    have hb := schur_complement L u z hn hu hz hg x hx
    have he : inner ℂ z (L x) = c := by
      rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
      simp
    rw [he, hc, sub_self, norm_zero] at hb
    by_contra h
    exact (mul_pos (by norm_num : (0.088 : ℝ) > 0) (norm_pos_iff.mpr h)).not_ge hb
  exact ⟨fun x hx h => hline x hx ⟨0, h.trans (zero_smul ℂ z).symm⟩, hline⟩

/-- The corrected left vector annihilates the image of the right complement. -/
theorem schur_left {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (u _z Z Y X : E)
    (h : ∃ c : ℂ, ContinuousLinearMap.adjoint L (Z - Y) = c • u)
    (hx : inner ℂ u X = 0) : inner ℂ (Z - Y) (L X) = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [← L.adjoint_inner_left, hc, inner_smul_left, hx, mul_zero]

#print axioms schur_ortho
#print axioms schur_left

end Karman.Wake
