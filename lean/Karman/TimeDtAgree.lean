import Karman.FourierUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Smooth periodic tests determine a square-integrable time derivative. -/

namespace Karman.Wake
open MeasureTheory
open scoped Real ContDiff

/-- Equality against all smooth periodic tests implies equality on almost every time slice. -/
theorem time_dt_agree (f g : ℝ → ℝ) (hf : MemLp f 2 dτ) (hg : MemLp g 2 dτ)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Function.Periodic φ (2 * π) →
      (∫ t, φ t * f t ∂dτ) = (∫ t, φ t * g t ∂dτ)) : f =ᵐ[dτ] g := by
  have test (φ : ℝ → ℝ) (hc : ContDiff ℝ ∞ φ) (hp : Function.Periodic φ (2 * π)) :
      Integrable (fun t => φ t * (f t - g t)) dτ ∧ (∫ t, φ t * (f t - g t) ∂dτ) = 0 := by
    have hφ : MemLp φ 2 dτ := (memLp_two_iff_integrable_sq hc.continuous.aestronglyMeasurable).mpr
      (hc.continuous.pow 2).integrableOn_Icc
    refine ⟨hφ.integrable_mul (hf.sub hg), ?_⟩
    simp only [mul_sub]
    rw [integral_sub (show Integrable (fun t => φ t * f t) dτ from hφ.integrable_mul hf)
      (show Integrable (fun t => φ t * g t) dτ from hφ.integrable_mul hg), h φ hc hp, sub_self]
  have hm : (∫ t, f t - g t ∂dτ) = 0 := by
    simpa only [one_mul] using (test (fun _ => 1) contDiff_const (fun _ => rfl)).2
  have hz (k : ℕ) (_ : 1 ≤ k) :
      (∫ t, Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I) * ((f t - g t : ℝ) : ℂ) ∂dτ) = 0 := by
    have hk : ContDiff ℝ ∞ (fun t : ℝ => (k : ℝ) * t) := contDiff_const.mul contDiff_id
    have hc := test _ hk.cos (by intro t; simp only [mul_add, Real.cos_add_nat_mul_two_pi])
    have hs := test _ hk.sin (by intro t; simp only [mul_add, Real.sin_add_nat_mul_two_pi])
    have he (t : ℝ) :
        Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I) * ((f t - g t : ℝ) : ℂ) =
          ((Real.cos (k * t) * (f t - g t) : ℝ) : ℂ) -
          ((Real.sin (k * t) * (f t - g t) : ℝ) : ℂ) * Complex.I := by
      rw [neg_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
        Complex.ofReal_mul, Complex.ofReal_mul]
      ring
    simp only [he]
    rw [integral_sub]
    · rw [integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hc.2, hs.2]
      simp
    · exact hc.1.ofReal
    · exact hs.1.ofReal.mul_const Complex.I
  filter_upwards [zero_modes (fun t => f t - g t) (hf.sub hg) hm hz] with t ht
  exact sub_eq_zero.mp ht

#print axioms time_dt_agree

end Karman.Wake
