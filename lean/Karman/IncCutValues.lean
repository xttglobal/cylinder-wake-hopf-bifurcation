import Karman.IncCutScale
import Karman.IncCutDeriv

/-! Fourier-normalized squared norms of the incident-field cutoff and its two high-frequency terms. -/

open MeasureTheory Real

namespace Karman.Wake

theorem inc_cut_values (t : ℝ) (ht : 0 < t) :
    (∫ y : ℝ, (1 / (1 + (y * t / 6) ^ 2)) ^ 2) / (2 * π) = 1 / (4 * (t / 6)) ∧
    (∫ y : ℝ, (2 / y * deriv (fun s : ℝ => 1 / (1 + (y * s / 6) ^ 2)) t) ^ 2) /
      (2 * π) = 1 / (2 * (t / 6)) / 6 ^ 2 ∧
    (∫ y : ℝ, (2 / y * (1 - 1 / (1 + (y * t / 6) ^ 2))) ^ 2) / (2 * π) =
      (t / 6) ^ 2 * (1 / (t / 6)) := by
  obtain ⟨hc, hd, hr⟩ := inc_cut_scale (t / 6) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have hs (y : ℝ) : y * t / 6 = y * (t / 6) := mul_div_assoc _ _ _
    simp_rw [hs]
    exact hc
  · have h (y : ℝ) :
        (2 / y * deriv (fun s : ℝ => 1 / (1 + (y * s / 6) ^ 2)) t) ^ 2 =
          (1 / 6 ^ 2) * (4 * (y * (t / 6)) / (1 + (y * (t / 6)) ^ 2) ^ 2) ^ 2 := by
      by_cases hy : y = 0
      · simp [hy]
      rw [(inc_cut_deriv t y ht hy).1.deriv]
      generalize 4 * (y * (t / 6)) / (1 + (y * (t / 6)) ^ 2) ^ 2 = z
      field_simp <;> ring
    simp_rw [h]
    rw [integral_const_mul, mul_div_assoc, hd]
    ring
  · have h (y : ℝ) : 2 / y * (1 - 1 / (1 + (y * t / 6) ^ 2)) =
        (t / 6) * (2 * (y * (t / 6)) / (1 + (y * (t / 6)) ^ 2)) := by
      by_cases hy : y = 0
      · simp [hy]
      exact (inc_cut_deriv t y ht hy).2
    simp_rw [h, mul_pow (t / 6)]
    rw [integral_const_mul, mul_div_assoc, hr]

#print axioms inc_cut_values

end Karman.Wake
