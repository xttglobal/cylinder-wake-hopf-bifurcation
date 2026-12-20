import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Round the transverse norm estimates for the wake and its two derivatives
up to the constants used in the downstream bounds. -/
theorem inc_profiles (A B C : ℝ)
    (ha : A ≤ 1.94 * Real.sqrt (0.414 * Real.sqrt (Real.pi / 2) * (1 + 1 / 72000)) +
      0.230 * Real.sqrt Real.pi / Real.sqrt 40 + 3.42 * Real.sqrt (0.59 * Real.pi / Real.sqrt 2) / 40)
    (hb : B ≤ 0.966 * Real.sqrt (0.414 * Real.sqrt (Real.pi / 2) *
        (2.75 + (1 / 4 + 4 * 3 / 16 + 4 * 15 / 64) / 18000)) +
      0.234 * Real.sqrt (Real.pi / 2) / Real.sqrt 40 +
      5.18 * Real.sqrt (0.59 * Real.pi / Real.sqrt 2) / 40)
    (hc : C ≤ 9.4 * Real.sqrt (0.414 * Real.sqrt (Real.pi / 2) * (1 / 4 + 3 / (16 * 18000))) +
      0.234 * Real.sqrt (Real.pi / 2) / (40 * Real.sqrt 40) +
      33.21 * Real.sqrt (0.59 * Real.pi / (2 * Real.sqrt 2)) / 40) :
    A ≤ 1.62 ∧ B ≤ 1.6 ∧ C ≤ 4.4 := by
  have hp := Real.pi_lt_d2.le
  have h2 : 1.4 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h40 : 6 ≤ Real.sqrt 40 := Real.le_sqrt_of_sq_le (by norm_num)
  have hr : Real.sqrt Real.pi ≤ 1.8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hp.trans (by norm_num)⟩
  have hs : Real.sqrt (Real.pi / 2) ≤ 1.26 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    calc
      Real.pi / 2 ≤ 3.15 / 2 := by gcongr
      _ ≤ 1.26 ^ 2 := by norm_num
  have ht : Real.sqrt (0.59 * Real.pi / Real.sqrt 2) ≤ 1.16 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    calc
      0.59 * Real.pi / Real.sqrt 2 ≤ 0.59 * 3.15 / 1.4 := by gcongr
      _ ≤ 1.16 ^ 2 := by norm_num
  have hu : Real.sqrt (0.59 * Real.pi / (2 * Real.sqrt 2)) ≤ 0.82 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    calc
      0.59 * Real.pi / (2 * Real.sqrt 2) ≤ 0.59 * 3.15 / (2 * 1.4) := by gcongr
      _ ≤ 0.82 ^ 2 := by norm_num
  refine ⟨ha.trans ?_, hb.trans ?_, hc.trans ?_⟩
  · have h : Real.sqrt (0.414 * Real.sqrt (Real.pi / 2) * (1 + 1 / 72000)) ≤ 0.73 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      refine le_trans (b := 0.414 * 1.26 * (1 + 1 / 72000)) ?_ (by norm_num)
      gcongr
    refine le_trans (b := 1.94 * 0.73 + 0.230 * 1.8 / 6 + 3.42 * 1.16 / 40) ?_ (by norm_num)
    gcongr
  · have h : Real.sqrt (0.414 * Real.sqrt (Real.pi / 2) *
        (2.75 + (1 / 4 + 4 * 3 / 16 + 4 * 15 / 64) / 18000)) ≤ 1.2 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      refine le_trans (b := 0.414 * 1.26 * (2.75 + (1 / 4 + 4 * 3 / 16 + 4 * 15 / 64) / 18000)) ?_ (by norm_num)
      gcongr
    refine le_trans (b := 0.966 * 1.2 + 0.234 * 1.26 / 6 + 5.18 * 1.16 / 40) ?_ (by norm_num)
    gcongr
  · have h : Real.sqrt (0.414 * Real.sqrt (Real.pi / 2) * (1 / 4 + 3 / (16 * 18000))) ≤ 0.37 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      refine le_trans (b := 0.414 * 1.26 * (1 / 4 + 3 / (16 * 18000))) ?_ (by norm_num)
      gcongr
    refine le_trans (b := 9.4 * 0.37 + 0.234 * 1.26 / (40 * 6) + 33.21 * 0.82 / 40) ?_ (by norm_num)
    gcongr

#print axioms inc_profiles

end Karman.Wake
