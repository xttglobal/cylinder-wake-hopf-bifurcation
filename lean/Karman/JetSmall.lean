import Karman.JetData
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum

namespace Karman.Wake

open JetData
open private dyadic from Karman.JetData

-- Each stored word is read from the literal `JetData.table` by one kernel lookup.
private theorem positive_entry (i a b : ℕ) (h : table.getD i (false, 0, 0) = (false, b, a)) :
    dyadic i = (a : ℝ) / 2 ^ b := by
  unfold dyadic
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- The constant trial coefficient in each mode has relative error at most one quarter. -/
theorem jet_small (k : ℕ) (hk : k ≤ 1) : dv k 0 ≤ vv k 0 / 4 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · change dyadic 73 ≤ dyadic 61 / 4
    rw [positive_entry 73 4731274386761987 85 (by decide +kernel),
      positive_entry 61 9007199254737941 53 (by decide +kernel)]
    norm_num
  · change dyadic 79 ≤ dyadic 67 / 4
    rw [positive_entry 79 2933062791448545 81 (by decide +kernel),
      positive_entry 67 281474976740851 48 (by decide +kernel)]
    norm_num

#print axioms jet_small

end Karman.Wake
