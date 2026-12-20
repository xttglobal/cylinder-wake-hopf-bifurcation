import Karman.GaussOmitted

/-! Pointwise cubic bounds with the polar area factor for the omitted mean. -/

namespace Karman.Wake
open Real

private theorem sqrt_cube_eq {x : ℝ} (hx : 0 ≤ x) : √x ^ 3 = x * √x := by
  rw [pow_succ, sq_sqrt hx]

theorem mean_alg_cube {l r θ a : ℝ} (hr : 1599 < r) (ha : 0 ≤ a)
    (hs : π < |θ| → a = 0)
    (hb : a ≤ 1 / (r * √(1 + 2 * polarY l r θ ^ 2))) :
    0 ≤ r * a ^ 3 ∧ r * a ^ 3 ≤ algCube l r θ := by
  have hpos : 0 < r := lt_trans (by norm_num) hr
  refine ⟨by positivity, ?_⟩
  unfold algCube
  split
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb 3) hpos.le).trans_eq ?_
    rw [div_pow, mul_pow, sqrt_cube_eq (by positivity)]
    field_simp
  · rename_i h
    simp [hs (lt_of_not_ge h)]

private theorem gauss_cube_bound {r a y : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hb : a ≤ exp (-(y ^ 2)) / √r) :
    r * a ^ 3 ≤ exp (-3 * y ^ 2) / √r := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb 3) hr.le).trans_eq ?_
  rw [div_pow, sqrt_cube_eq hr.le, ← exp_nat_mul,
    show (↑(3 : ℕ) : ℝ) * (-(y ^ 2)) = -3 * y ^ 2 by norm_num <;> ring]
  field_simp

theorem mean_outer_cube {l r θ a : ℝ} (hr : 1600 < r) (ha : 0 ≤ a)
    (hs : ¬ (|θ| ≤ π ∧ r * cos θ ≤ 1600) → a = 0)
    (hb : a ≤ exp (-((polarY l r θ) ^ 2)) / √r) :
    0 ≤ r * a ^ 3 ∧ r * a ^ 3 ≤ outerCube l r θ := by
  have hpos : 0 < r := lt_trans (by norm_num) hr
  refine ⟨by positivity, ?_⟩
  unfold outerCube
  split
  · exact gauss_cube_bound hpos ha hb
  · rename_i h
    simp [hs h]

theorem mean_collar_cube {l r θ a : ℝ} (hr : r ∈ Set.Ioc (1599 : ℝ) 1600) (ha : 0 ≤ a)
    (hs : π < |θ| → a = 0)
    (hb : a ≤ exp (-((polarY l (3200 - r) θ) ^ 2)) / √(3200 - r)) :
    0 ≤ r * a ^ 3 ∧ r * a ^ 3 ≤ collarCube l r θ := by
  have hpos : 0 < r := lt_trans (by norm_num) hr.1
  refine ⟨by positivity, ?_⟩
  unfold collarCube
  split
  · have href : r ≤ 3200 - r := by linarith only [hr.2]
    exact (mul_le_mul_of_nonneg_right href (pow_nonneg ha 3)).trans
      (gauss_cube_bound (hpos.trans_le href) ha hb)
  · rename_i h
    simp [hs (lt_of_not_ge h)]

#print axioms mean_alg_cube
#print axioms mean_outer_cube
#print axioms mean_collar_cube

end Karman.Wake
