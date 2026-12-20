import Karman.Statement
import Mathlib.Analysis.Fourier.AddCircle

/-! Fourier uniqueness for real-valued time slices on a full period. -/

namespace Karman.Wake
open MeasureTheory Set
open scoped Real ComplexConjugate

-- Adapted from OAI.Coulomb.fourierOn_ae_zero in
-- ../quintic/inputs/openai-math/lean/OAI/Analysis/CoulombRadii/FormDomain/OrbitalHilbertBasis.lean
private lemma fourierOn_ae_zero {a b : ℝ} {f : ℝ → ℂ} (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Ioc a b)))
    (hz : ∀ n : ℤ, fourierCoeffOn hab f n = 0) :
    f =ᵐ[volume.restrict (Ioc a b)] 0 := by
  have hp := tsum_sq_fourierCoeffOn hab hf
  simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), tsum_zero,
    smul_eq_mul, intervalIntegral.integral_of_le hab.le] at hp
  have hnorm : (∫ x in Ioc a b, ‖f x‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hp.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hab.ne'))
  have hz' := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x‖)
    hf.norm.integrable_sq).1 hnorm
  filter_upwards [hz'] with x hx
  simpa using hx

private lemma fourier_nat_period (k : ℕ) (t : ℝ) :
    fourier (-(k : ℤ)) (t : AddCircle (2 * π)) =
      Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I) := by
  rw [fourier_coe_apply, Int.cast_neg, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  rw [div_eq_iff (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))]
  ring

/-- A real square-integrable time slice is determined by its mean and its positive modes. -/
theorem zero_modes (f : ℝ → ℝ) (h : MemLp f 2 dτ) (hm : (∫ t, f t ∂dτ) = 0)
    (hz : ∀ k : ℕ, 1 ≤ k → (∫ t, Complex.exp (-(k:ℂ)*(t:ℂ)*Complex.I) * (f t : ℂ) ∂dτ) = 0) :
    f =ᵐ[dτ] 0 := by
  have hπ : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  have hd : volume.restrict (Ioc 0 (2 * π)) = dτ := restrict_Ioc_eq_restrict_Icc
  have hnat (k : ℕ) :
      (∫ t, fourier (-(k : ℤ)) (t : AddCircle (2 * π)) * (f t : ℂ) ∂dτ) = 0 := by
    cases k with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, fourier_zero, one_mul, integral_complex_ofReal, hm,
        Complex.ofReal_zero]
    | succ k =>
      simp only [fourier_nat_period]
      exact hz _ (Nat.succ_pos _)
  have hall (n : ℤ) :
      (∫ t, fourier (-n) (t : AddCircle (2 * π)) * (f t : ℂ) ∂dτ) = 0 := by
    rcases Int.natAbs_eq n with hn | hn
    · rw [hn]
      exact hnat _
    · rw [hn]
      have hc := congrArg (conj : ℂ → ℂ) (hnat n.natAbs)
      rw [← integral_conj, map_zero] at hc
      simpa only [map_mul, Complex.conj_ofReal, ← fourier_neg] using hc
  have hf : MemLp (fun t => (f t : ℂ)) 2 (volume.restrict (Ioc 0 (2 * π))) := by
    rw [hd]
    exact h.ofReal
  have hcoeff (n : ℤ) : fourierCoeffOn hπ (fun t => (f t : ℂ)) n = 0 := by
    rw [fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le hπ.le, hd]
    simp only [smul_eq_mul, hall, smul_zero]
  have he := fourierOn_ae_zero hπ hf hcoeff
  rw [hd] at he
  filter_upwards [he] with t ht
  exact Complex.ofReal_eq_zero.mp ht

#print axioms zero_modes
end Karman.Wake
