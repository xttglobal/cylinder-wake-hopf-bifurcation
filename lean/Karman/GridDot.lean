import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Sum the per-entry rounding errors in a sampled dot product. Cauchy–Schwarz
controls the relative part, and the grid size bounds the additive part. -/
theorem grid_dot {ι : Type} [Fintype ι] (a b d : ι → ℂ) (r v : ℝ) (s z : ℂ)
    (hr : 0 ≤ r) (hv : 0 ≤ v) (ha : ∑ i, ‖a i‖^2 = r^2) (hb : ∑ i, ‖b i‖^2 = v^2)
    (hs : s = ∑ i, star (a i) * b i) (hz : z = ∑ i, d i)
    (hd : ∀ i, ‖star (a i) * b i - d i‖ ≤ 9.99e-9*‖a i‖*‖b i‖ + 1/10^160)
    (hn : Fintype.card ι ≤ 10^20) :
    ‖s - z‖ ≤ 9.99e-9*r*v + 1/10^140 := by
  have hcs : ∑ i, ‖a i‖ * ‖b i‖ ≤ r * v := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hr hv)
    rw [mul_pow, ← ha, ← hb]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
  have hcard : (Fintype.card ι : ℝ) ≤ 10^20 := by exact_mod_cast hn
  rw [hs, hz, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, (9.99e-9 * ‖a i‖ * ‖b i‖ + 1/10^160) :=
      norm_sum_le_of_le _ fun i _ => hd i
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left hcs (by norm_num)) ?_
      exact (mul_le_mul_of_nonneg_right hcard (by norm_num : (0 : ℝ) ≤ 1/10^160)).trans
        (by norm_num)

#print axioms grid_dot

end Karman.Wake
