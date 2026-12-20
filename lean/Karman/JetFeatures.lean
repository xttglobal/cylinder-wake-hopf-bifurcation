import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum

/-! # Error allowance for a pair of trial feature columns -/

namespace Karman.Wake

/-- The pairing allowance absorbs the relative inflation of both column bounds
and both perturbation bounds, while keeping the absolute rounding floor fixed. -/
theorem jet_features {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (r v r₀ v₀ : F) (R V d e : ℝ) (p : ℂ)
    (hr : ‖r₀‖ ≤ 1.00000001 * R) (hv : ‖v₀‖ ≤ 1.00000001 * V)
    (hd : ‖r - r₀‖ ≤ 1.00000001 * d) (he : ‖v - v₀‖ ≤ 1.00000001 * e)
    (hp : ‖inner ℂ v₀ r₀ - p‖ ≤ 0.00000001 * R * V + 1 / 10 ^ 135) :
    ‖inner ℂ v r - p‖ ≤
      (R * e + d * (V + e) + 0.00000001 * R * V) * 1.0000001 + 1 / 10 ^ 135 := by
  have nonneg {x : F} {X : ℝ} (hx : ‖x‖ ≤ 1.00000001 * X) : 0 ≤ X :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hx) (by norm_num)
  have pair {x y : F} {X Y : ℝ}
      (hx : ‖x‖ ≤ 1.00000001 * X) (hy : ‖y‖ ≤ 1.00000001 * Y) :
      ‖inner ℂ x y‖ ≤ Y * X * 1.0000001 := by
    refine (norm_inner_le_norm _ _).trans
      ((mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)).trans ?_)
    rw [mul_mul_mul_comm, mul_comm X Y, mul_comm (1.00000001 * 1.00000001)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg (nonneg hy) (nonneg hx))
  have hv' : ‖v‖ ≤ 1.00000001 * (V + e) := by
    rw [mul_add]
    exact (norm_le_norm_add_norm_sub' v v₀).trans (add_le_add hv he)
  have hpert := (norm_add_le _ _).trans (add_le_add (pair he hr) (pair hv' hd))
  have hsplit : inner ℂ v r - p =
      inner ℂ (v - v₀) r₀ + inner ℂ v (r - r₀) + (inner ℂ v₀ r₀ - p) := by
    rw [inner_sub_left, inner_sub_right, add_comm (inner ℂ v r₀ - _),
      sub_add_sub_cancel, sub_add_sub_cancel]
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add hpert hp)).trans ?_
  rw [← add_assoc, add_mul, add_mul]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  exact le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (by norm_num) (nonneg hr)) (nonneg hv)) (by norm_num)

#print axioms jet_features

end Karman.Wake
