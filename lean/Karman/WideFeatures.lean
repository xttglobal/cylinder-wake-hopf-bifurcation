import Karman.JetData
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum

/-! # Error allowance for grouped direct pairings

Adapted from `lean/Karman/JetFeatures.lean` with separate inflation of the
column bounds and the final pairing allowance.
-/

noncomputable section
namespace Karman.Wake

open JetData

def wideFee (i j : ℕ) := (rr 0 i * dv 1 j + dr 0 i * (vv 1 j + dv 1 j) +
  0.00000001 * rr 0 i * vv 1 j) * 1.00000001 + 1 / 10 ^ 140

theorem wide_features {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (r v r₀ v₀ : F) (i j : ℕ)
    (hr : ‖r₀‖ ≤ 1.00000001 * rr 0 i) (hv : ‖v₀‖ ≤ 1.00000001 * vv 1 j)
    (hd : ‖r - r₀‖ ≤ 1.00000001 * dr 0 i) (he : ‖v - v₀‖ ≤ 1.00000001 * dv 1 j)
    (hp : ‖inner ℂ v₀ r₀ - pairing 0 i j‖ ≤ 0.00000001 * rr 0 i * vv 1 j + 1 / 10 ^ 140) :
    ‖inner ℂ v r - pairing 0 i j‖ ≤ wideFee i j * 1.00000001 := by
  have nonneg {x : F} {X : ℝ} (hx : ‖x‖ ≤ 1.00000001 * X) : 0 ≤ X :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hx) (by norm_num)
  have pair {x y : F} {X Y : ℝ}
      (hx : ‖x‖ ≤ 1.00000001 * X) (hy : ‖y‖ ≤ 1.00000001 * Y) :
      ‖inner ℂ x y‖ ≤ Y * X * (1.00000001 * 1.00000001) := by
    refine (norm_inner_le_norm _ _).trans
      ((mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)).trans ?_)
    rw [mul_mul_mul_comm, mul_comm X Y, mul_comm (1.00000001 * 1.00000001)]
  have hv' : ‖v‖ ≤ 1.00000001 * (vv 1 j + dv 1 j) := by
    rw [mul_add]
    exact (norm_le_norm_add_norm_sub' v v₀).trans (add_le_add hv he)
  have hpert := (norm_add_le _ _).trans (add_le_add (pair he hr) (pair hv' hd))
  have hsplit : inner ℂ v r - pairing 0 i j =
      inner ℂ (v - v₀) r₀ + inner ℂ v (r - r₀) + (inner ℂ v₀ r₀ - pairing 0 i j) := by
    rw [inner_sub_left, inner_sub_right, add_comm (inner ℂ v r₀ - _),
      sub_add_sub_cancel, sub_add_sub_cancel]
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add hpert hp)).trans ?_
  rw [← add_assoc, wideFee, add_mul, mul_assoc _ (1.00000001 : ℝ), add_mul, add_mul]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · exact le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (by norm_num) (nonneg hr)) (nonneg hv)) (by norm_num)
  · exact le_mul_of_one_le_right (by norm_num) (by norm_num)

#print axioms wide_features

end Karman.Wake
