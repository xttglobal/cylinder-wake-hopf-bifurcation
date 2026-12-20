import Mathlib.Analysis.Complex.Norm

/-! # Upward rounding of the complex norm in `pairing.py` -/

namespace Karman.Wake

/-- The pairing calculation rounds up at scale `10 ^ 25`. -/
noncomputable def pairNorm (z : ℂ) : ℝ :=
  (1 + (Nat.sqrt ⌊(z.re ^ 2 + z.im ^ 2) * (10 : ℝ) ^ 50⌋₊ : ℝ)) / (10 : ℝ) ^ 25

theorem pair_norm (z : ℂ) : ‖z‖ ≤ pairNorm z := by
  have h := Nat.lt_of_floor_lt (Nat.lt_succ_sqrt' ⌊(z.re ^ 2 + z.im ^ 2) * 10 ^ 50⌋₊)
  rw [Nat.cast_pow, Nat.cast_succ, add_comm _ (1 : ℝ)] at h
  rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, pairNorm,
    Real.sqrt_le_left (by positivity), div_pow, ← pow_mul, le_div_iff₀ (by positivity)]
  exact h.le

#print axioms pair_norm

end Karman.Wake
