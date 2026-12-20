import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic

namespace Karman.Wake

/-- Every orthonormal pair spans a unit vector in the kernel of the functional,
so the lower bound on that kernel is attained or exceeded in the plane. -/
theorem plane_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →L[ℂ] E) (f : E →L[ℂ] ℂ) (c : ℝ) (h : ∀ x, f x = 0 → c * ‖x‖ ≤ ‖L x‖)
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : inner ℂ u v = 0) :
    ∃ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 ∧ c ≤ ‖L (a • u + b • v)‖ := by
  by_cases hfu : f u = 0
  · refine ⟨1, 0, by simp, ?_⟩
    simpa [hu] using h u hfu
  have hsq (a b : ℂ) : ‖a • u + b • v‖^2 = ‖a‖^2 + ‖b‖^2 := by
    have ho : inner ℂ (a • u) (b • v) = 0 := by
      simp [inner_smul_left, inner_smul_right, hp]
    simpa only [norm_smul, hu, hv, mul_one, sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  let x := f v • u + (-f u) • v
  have hx : x ≠ 0 := by
    have hpos : 0 < ‖x‖^2 := by
      unfold x
      rw [hsq, norm_neg]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hfu))
    exact fun hz => by simp [hz] at hpos
  have hfx : f x = 0 := by
    unfold x
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      neg_mul, mul_comm (f v), add_neg_cancel]
  let d := (‖x‖ : ℂ)⁻¹
  have hd : ‖d • x‖ = 1 := norm_smul_inv_norm hx
  refine ⟨d * f v, d * (-f u), ?_, ?_⟩
  · rw [← hsq, mul_smul, mul_smul, ← smul_add, hd, one_pow]
  · rw [mul_smul, mul_smul, ← smul_add]
    simpa only [hd, mul_one] using h (d • x) (by rw [map_smul, hfx, smul_zero])

#print axioms plane_vector

end Karman.Wake
