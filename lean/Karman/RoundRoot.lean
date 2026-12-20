import Mathlib.Analysis.Real.Sqrt

/-! # Upward rounding for the square root in `patchbound.py` -/

namespace Karman.Wake

/-- Take the successor of the integer square root at scale `10 ^ 60`. -/
noncomputable def roundRoot (x : ℝ) : ℝ :=
  (1 + (Nat.sqrt ⌊x * 10 ^ 60⌋₊ : ℝ)) / 10 ^ 30

theorem sqrt_roundRoot (x : ℝ) : Real.sqrt x ≤ roundRoot x := by
  have h := Nat.lt_of_floor_lt (Nat.lt_succ_sqrt' ⌊x * 10 ^ 60⌋₊)
  rw [Nat.cast_pow, Nat.cast_succ, add_comm _ (1 : ℝ)] at h
  rw [roundRoot, Real.sqrt_le_left (by positivity), div_pow, ← pow_mul,
    le_div_iff₀ (by positivity)]
  exact h.le

theorem roundRoot_mono : Monotone roundRoot := by
  intro x y h
  unfold roundRoot
  gcongr

#print axioms sqrt_roundRoot
#print axioms roundRoot_mono

end Karman.Wake
