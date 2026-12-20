import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # Numerical bound for the corrected Gaussian wake estimate -/

namespace Karman.Wake

/-- Combine the two algebraic estimates and the Gaussian estimate, including the
reflected collar. The downstream term in the Gaussian cube retains the radial
factor `1 / 1599`. The separate correction is bounded by `hd`. -/
theorem gauss_total {l a b c d : ℝ} (hl : 23.44 ≤ l)
    (ha : a ^ 3 ≤ 2 * Real.pi / 1599)
    (hb : b ^ 3 ≤ 4 * Real.pi / (3 * Real.sqrt (2 * l) * 1599 * Real.sqrt 1599))
    (hc : c ^ 3 ≤ Real.sqrt (Real.pi ^ 3 / (1.5 * l)) * (4 / (3 * l * 1599)) +
      Real.sqrt (Real.pi ^ 3 / (3 * l)) / 1599)
    (hd : d ≤ 0.0021) :
    d + 0.26 * (0.230 * a + 3.42 * b + 1.94 * c) < 0.06903 := by
  have hp : Real.pi ≤ 3.141592654 := Real.pi_lt_d20.le.trans (by norm_num)
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have ha' : a < 0.1578013 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    calc
      a ^ 3 ≤ 2 * Real.pi / 1599 := ha
      _ ≤ 2 * 3.141592654 / 1599 := by gcongr
      _ < 0.1578013 ^ 3 := by norm_num
  have hb' : b < 0.0212296 := by
    have hs : 6.84689 ≤ Real.sqrt (2 * l) := by
      apply Real.le_sqrt_of_sq_le
      calc
        (6.84689 : ℝ) ^ 2 ≤ 2 * 23.44 := by norm_num
        _ ≤ 2 * l := by gcongr
    have ht : 39.98749 ≤ Real.sqrt 1599 := Real.le_sqrt_of_sq_le (by norm_num)
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    calc
      b ^ 3 ≤ 4 * Real.pi / (3 * Real.sqrt (2 * l) * 1599 * Real.sqrt 1599) := hb
      _ ≤ 4 * 3.141592654 / (3 * 6.84689 * 1599 * 39.98749) := by gcongr
      _ < 0.0212296 ^ 3 := by norm_num
  have hc' : c < 0.0765562 := by
    have hs : Real.sqrt (Real.pi ^ 3 / (1.5 * l)) ≤ 0.939076 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      calc
        Real.pi ^ 3 / (1.5 * l) ≤ 3.141592654 ^ 3 / (1.5 * 23.44) := by gcongr
        _ ≤ 0.939076 ^ 2 := by norm_num
    have ht : Real.sqrt (Real.pi ^ 3 / (3 * l)) ≤ 0.664027 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      calc
        Real.pi ^ 3 / (3 * l) ≤ 3.141592654 ^ 3 / (3 * 23.44) := by gcongr
        _ ≤ 0.664027 ^ 2 := by norm_num
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    calc
      c ^ 3 ≤ Real.sqrt (Real.pi ^ 3 / (1.5 * l)) * (4 / (3 * l * 1599)) +
          Real.sqrt (Real.pi ^ 3 / (3 * l)) / 1599 := hc
      _ ≤ 0.939076 * (4 / (3 * 23.44 * 1599)) + 0.664027 / 1599 := by gcongr
      _ < 0.0765562 ^ 3 := by norm_num
  calc
    d + 0.26 * (0.230 * a + 3.42 * b + 1.94 * c) ≤
      0.0021 + 0.26 * (0.230 * 0.1578013 + 3.42 * 0.0212296 + 1.94 * 0.0765562) := by
      gcongr
    _ < 0.06903 := by norm_num

#print axioms gauss_total

end Karman.Wake
