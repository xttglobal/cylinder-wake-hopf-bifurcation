import Karman.PhysicalEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Phase amplitude estimates for the oscillatory velocity -/

namespace Karman.Wake
open MeasureTheory

private theorem euclidean_le_sup (v : Idx → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2))‖ ≤ Real.sqrt 2 * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  calc
    _ ≤ Real.sqrt (‖v‖ ^ 2 + ‖v‖ ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v 0) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v 1) 2))
    _ = _ := by rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

/-- Passing from the coordinate sup norm in `Ynorm` to the Euclidean norm
in the energy space costs at most a factor of √2. -/
theorem waveform_bound (u : Oscillation) (hu : Y u) :
    ‖waveform u‖ ≤ Real.sqrt 2 * Ynorm u := by
  have h : MemLp (oscillatory u) 2 spacetime := hu.2.2.2.1
  calc
    ‖waveform u‖ ≤ Real.sqrt 2 * ‖h.toLp (oscillatory u)‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [waveform_ae hu, h.coeFn_toLp] with y hy hy'
      rw [hy, hy']
      exact euclidean_le_sup (oscillatory u y)
    _ ≤ Real.sqrt 2 * Ynorm u := by
      rw [Lp.norm_toLp, toReal_eLpNorm h.aestronglyMeasurable, Ynorm]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact (le_add_of_nonneg_right lpNorm_nonneg).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => add_nonneg lpNorm_nonneg
          (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)))

/-- The two phase tests control the amplitude uniformly in the time shift. -/
theorem phase_bound (φ ψ : EnergySpace →L[ℝ] ℝ) (u : Oscillation) (hu : Y u) :
    Real.sqrt ((φ (waveform u)) ^ 2 + (ψ (waveform u)) ^ 2) ≤
      (‖φ‖ + ‖ψ‖) * Real.sqrt 2 * Ynorm u := by
  calc
    _ ≤ ‖φ (waveform u)‖ + ‖ψ (waveform u)‖ := by
      simpa only [Complex.norm_eq_sqrt_sq_add_sq, Real.norm_eq_abs] using
        Complex.norm_le_abs_re_add_abs_im ⟨φ (waveform u), ψ (waveform u)⟩
    _ ≤ (‖φ‖ + ‖ψ‖) * ‖waveform u‖ := by
      rw [add_mul]
      exact add_le_add (φ.le_opNorm _) (ψ.le_opNorm _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (waveform_bound u hu) (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- A rotation of the phase coordinates preserves the absolute amplitude. -/
theorem phase_rotation (a b x θ : ℝ) (h1 : a = x * Real.cos θ) (h2 : b = x * Real.sin θ) :
    Real.sqrt (a ^ 2 + b ^ 2) = |x| := by
  rw [h1, h2, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq_eq_abs]

#print axioms waveform_bound
#print axioms phase_bound
#print axioms phase_rotation

end Karman.Wake
