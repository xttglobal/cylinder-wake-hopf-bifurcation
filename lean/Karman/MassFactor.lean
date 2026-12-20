import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Accumulated relative error for at most four million mass factors. -/
theorem mass_factor (n : ℕ) (hn : n ≤ 4000000) (δ : Fin n → ℝ)
    (h : ∀ i, |δ i - 1| ≤ 1/10^15) :
    |(∏ i, δ i) - 1| ≤ 0.0000000041 := by
  let ε : ℝ := 1 / 10 ^ 15
  have hlo (i : Fin n) : 1 + -ε ≤ δ i := by
    rw [add_comm]
    exact le_sub_iff_add_le.mp (abs_le.mp (h i)).1
  have hhi (i : Fin n) : δ i ≤ ε + 1 :=
    sub_le_iff_le_add.mp (abs_le.mp (h i)).2
  have hp : 0 < 1 + -ε := by norm_num [ε]
  have hn' : (n : ℝ) ≤ 4000000 := by exact_mod_cast hn
  have hb : 0.999999996 ≤ (1 + -ε) ^ n := by
    calc
      (0.999999996 : ℝ) = 1 + 4000000 * -ε := by norm_num [ε]
      _ ≤ 1 + (n : ℝ) * -ε :=
        add_le_add_right (mul_le_mul_of_nonpos_right hn' (by norm_num [ε])) _
      _ ≤ _ := one_add_mul_le_pow (by norm_num [ε]) n
  apply abs_le.mpr
  constructor
  · apply le_sub_iff_add_le.mpr
    calc
      _ ≤ (0.999999996 : ℝ) := by norm_num
      _ ≤ (1 + -ε) ^ n := hb
      _ = ∏ _i : Fin n, (1 + -ε) := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ i, δ i := Finset.prod_le_prod (fun _ _ => hp.le) (fun i _ => hlo i)
  · apply sub_le_iff_le_add.mpr
    calc
      (∏ i, δ i) ≤ ∏ _i : Fin n, (ε + 1) :=
        Finset.prod_le_prod (fun i _ => hp.le.trans (hlo i)) (fun i _ => hhi i)
      _ = (ε + 1) ^ n := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ 0.0000000041 + 1 := by
        -- Pair each upper factor with the lower one, so their product is at most one.
        apply le_of_mul_le_mul_right _ (pow_pos hp n)
        calc
          _ = ((ε + 1) * (1 + -ε)) ^ n := (mul_pow _ _ _).symm
          _ ≤ 1 := pow_le_one₀ (by norm_num [ε]) (by norm_num [ε])
          _ ≤ (0.0000000041 + 1 : ℝ) * 0.999999996 := by norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)

#print axioms mass_factor

end Karman.Wake
