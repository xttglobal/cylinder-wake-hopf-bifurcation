import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- A nonzero harmonic orbit determines two continuous phase coordinates on the
ambient inner product space. The rotation laws only need to hold on the image of M. -/
theorem rot_coord {X H : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : X →L[ℝ] H) (R : ℝ → X →L[ℝ] X) (v : X)
    (hne : M v ≠ 0) (hi : ∀ t x, ‖M (R t x)‖ = ‖M x‖)
    (hcomp : ∀ t s x, M (R t (R s x)) = M (R (t + s) x))
    (hv : ∀ t, M (R t v) = Real.cos t • M v - Real.sin t • M (-(R (Real.pi / 2) v))) :
    ∃ φ ψ : H →L[ℝ] ℝ, φ (M v) = 1 ∧ ψ (M v) = 0 ∧
      (∀ t y, φ (M (R t y)) = Real.cos t * φ (M y) + Real.sin t * ψ (M y)) ∧
      (∀ t y, ψ (M (R t y)) = Real.cos t * ψ (M y) - Real.sin t * φ (M y)) := by
  have hinner (t : ℝ) (x y : X) :
      inner ℝ (M (R t x)) (M (R t y)) = inner ℝ (M x) (M y) := by
    simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add, hi]
  -- Shift the rotation to the harmonic orbit, where its coefficients are known.
  have hshift (s t : ℝ) (y : X) :
      inner ℝ (M (R s v)) (M (R t y)) =
        Real.cos (s - t) * inner ℝ (M v) (M y) -
        Real.sin (s - t) * inner ℝ (M (-(R (Real.pi / 2) v))) (M y) := by
    have h := hinner t (R (s - t) v) y
    rw [hcomp, show t + (s - t) = s by rw [add_comm, sub_add_cancel],
      hv (s - t), inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h
    exact h
  have hfirst (t : ℝ) (y : X) :
      inner ℝ (M v) (M (R t y)) =
        Real.cos t * inner ℝ (M v) (M y) +
        Real.sin t * inner ℝ (M (-(R (Real.pi / 2) v))) (M y) := by
    simpa only [hv 0, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero,
      zero_sub, Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add] using hshift 0 t y
  have hsecond (t : ℝ) (y : X) :
      inner ℝ (M (-(R (Real.pi / 2) v))) (M (R t y)) =
        Real.cos t * inner ℝ (M (-(R (Real.pi / 2) v))) (M y) -
        Real.sin t * inner ℝ (M v) (M y) := by
    simpa only [map_neg, inner_neg_left, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      neg_sub] using congrArg Neg.neg (hshift (Real.pi / 2) t y)
  have horth : inner ℝ (M (-(R (Real.pi / 2) v))) (M v) = 0 := by
    have h := hfirst (Real.pi / 2) v
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, one_mul,
      real_inner_comm (M (R (Real.pi / 2) v)) (M v)] at h
    rw [map_neg, inner_neg_left] at h ⊢
    linarith only [h]
  refine ⟨(‖M v‖ ^ 2)⁻¹ • innerSL ℝ (M v),
    (‖M v‖ ^ 2)⁻¹ • innerSL ℝ (M (-(R (Real.pi / 2) v))), ?_, ?_, ?_, ?_⟩
  · simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))]
  · simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, horth, mul_zero]
  · intro t y
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, hfirst]
    ring
  · intro t y
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, hsecond]
    ring

#print axioms rot_coord

end Karman.Wake
