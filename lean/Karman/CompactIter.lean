import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- A relative loss of at most 10⁻¹⁵ per step accumulates to at most
10⁻⁹ over a million steps. -/
theorem compact_iter (s : ℕ → ℝ) (n : ℕ) (hn : n ≤ 1000000) (hs : 0 ≤ s 0)
    (h : ∀ i < n, 0.999999999999999 * s i ≤ s (i+1)) :
    0.999999999 * s 0 ≤ s n := by
  have hiter : ∀ k ≤ n, 0.999999999999999 ^ k * s 0 ≤ s k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by norm_num)).trans
        (h k hk)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hs) (hiter n le_rfl)
  have hn' : (n : ℝ) ≤ 1000000 := by exact_mod_cast hn
  calc
    (0.999999999 : ℝ) = 1 + 1000000 * (-0.000000000000001) := by norm_num
    _ ≤ 1 + (n : ℝ) * (-0.000000000000001) :=
      add_le_add_right (mul_le_mul_of_nonpos_right hn' (by norm_num)) _
    _ ≤ (1 + (-0.000000000000001 : ℝ)) ^ n := one_add_mul_le_pow (by norm_num) n
    _ = _ := by rw [show (1 + (-0.000000000000001 : ℝ)) = 0.999999999999999 by norm_num]

#print axioms compact_iter

end Karman.Wake
