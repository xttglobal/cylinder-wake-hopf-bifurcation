import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace Karman.Wake

/-- If no plane satisfies the upper bound, the opposite bound holds on the
kernel of one continuous functional. -/
theorem moment_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →L[ℂ] E) (c : ℝ) (hc : 0 < c)
    (h : ∀ x y : E, (∀ a b : ℂ, ‖L (a • x + b • y)‖ ≤ c * ‖a • x + b • y‖) →
      ¬ LinearIndependent ℂ ![x, y]) :
    ∃ f : E →L[ℂ] ℂ, ∀ x, f x = 0 → c * ‖x‖ ≤ ‖L x‖ := by
  by_cases hall : ∀ x, c * ‖x‖ ≤ ‖L x‖
  · exact ⟨0, fun x _ => hall x⟩
  obtain ⟨v, hv⟩ := not_forall.mp hall
  have hv' := lt_of_not_ge hv
  let f := (innerSL ℂ (L v)).comp L - c ^ 2 • innerSL ℂ v
  -- The mixed term in the squared norm comparison vanishes on the kernel.
  have hmix (a : ℂ) (y : E) (hy : f y = 0) :
      RCLike.re (inner ℂ (L (a • v)) (L y)) = c ^ 2 * RCLike.re (inner ℂ (a • v) y) := by
    change inner ℂ (L v) (L y) - c ^ 2 • inner ℂ v y = 0 at hy
    rw [map_smul, inner_smul_left, inner_smul_left, sub_eq_zero.mp hy, mul_smul_comm,
      RCLike.smul_re]
  have hfv : f v ≠ 0 := by
    intro he
    have heq := hmix 1 v he
    rw [one_smul, inner_self_eq_norm_sq, inner_self_eq_norm_sq, ← mul_pow] at heq
    exact ((sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mpr hv').ne heq
  refine ⟨f, ?_⟩
  intro x hx
  by_contra! hbad
  have hx' : x ≠ 0 := by
    intro he
    simp [he] at hbad
  have hi : LinearIndependent ℂ ![v, x] := by
    refine linearIndependent_fin2.mpr ⟨hx', ?_⟩
    intro b hb
    change b • x = v at hb
    exact hfv (by rw [← hb, map_smul, hx, smul_zero])
  refine h v x ?_ hi
  have hscale (y : E) (hy : ‖L y‖ < c * ‖y‖) (a : ℂ) :
      ‖L (a • y)‖ ^ 2 ≤ c ^ 2 * ‖a • y‖ ^ 2 := by
    rw [← mul_pow]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mpr
    rw [map_smul, norm_smul, norm_smul, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
  intro a b
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mp
  rw [map_add, mul_pow, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ),
    hmix a (b • x) (by rw [map_smul, hx, smul_zero]), mul_add, mul_add,
    mul_left_comm (c ^ 2) 2]
  exact add_le_add (add_le_add_left (hscale v hv' a) _) (hscale x hbad b)

#print axioms moment_gap

end Karman.Wake
