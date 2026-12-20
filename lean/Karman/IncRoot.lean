import Karman.FourthMass
import Mathlib.Analysis.Real.Sqrt

/-! Upward rounding to 36 decimal places in `meanscalar.py`, adapted from
`Karman/RoundRoot.lean` and `Karman/OverlapPrice.lean`. -/

namespace Karman.Wake

/-- Take the successor of the integer square root at scale `10 ^ 72`. -/
noncomputable def incRoot (x : ℝ) : ℝ :=
  (1 + (Nat.sqrt ⌊x * 10 ^ 72⌋₊ : ℝ)) / 10 ^ 36

theorem sqrt_incRoot (x : ℝ) : Real.sqrt x ≤ incRoot x := by
  have h := Nat.lt_of_floor_lt (Nat.lt_succ_sqrt' ⌊x * 10 ^ 72⌋₊)
  rw [Nat.cast_pow, Nat.cast_succ, add_comm _ (1 : ℝ)] at h
  rw [incRoot, Real.sqrt_le_left (by positivity), div_pow, ← pow_mul,
    le_div_iff₀ (by positivity)]
  exact h.le

theorem incRoot_mono : Monotone incRoot := by
  intro x y h
  unfold incRoot
  gcongr

theorem inc_root_fourth {K V L F : ℝ} (hk : 0 < K) (hv : 0 ≤ V) (hf : 0 ≤ F)
    (hY : L^2 ≤ 1 / (2*Real.pi) * F^2)
    (hH : F^4 ≤ V^4 * (Real.pi / K^2)) :
    L ≤ V * incRoot (incRoot (1/(12.56 * K^2))) := by
  rw [mul_comm V]
  refine (fourth_mass hk hv hf hY hH).trans (mul_le_mul_of_nonneg_right ?_ hv)
  exact (sqrt_incRoot _).trans (incRoot_mono (sqrt_incRoot _))

#print axioms sqrt_incRoot
#print axioms incRoot_mono
#print axioms inc_root_fourth

end Karman.Wake
