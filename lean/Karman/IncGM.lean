import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Gaussian moments for the three weighted integrals in the wake estimate. -/

open Real MeasureTheory

namespace Karman.Wake

private noncomputable def gm (n : ℕ) (y : ℝ) : ℝ := y ^ n * Real.exp (-2 * y ^ 2)

private theorem gm_integrable (n : ℕ) : Integrable (gm n) := by
  have hn : (-1 : ℝ) < n := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)
  unfold gm
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2) hn

-- Integrate the derivative of y^(n+1) exp(-2y²) over the whole line.
private theorem gm_step (n : ℕ) :
    (∫ y, gm (n + 2) y) = ((n : ℝ) + 1) / 4 * (∫ y, gm n y) := by
  have hd (y : ℝ) : HasDerivAt (gm (n + 1))
      (((n : ℝ) + 1) * gm n y - 4 * gm (n + 2) y) y := by
    refine ((hasDerivAt_pow (n + 1) y).fun_mul
      (((hasDerivAt_pow 2 y).const_mul (-2)).exp)).congr_deriv ?_
    norm_num [gm, pow_add]
    ring
  have ha := (gm_integrable n).const_mul ((n : ℝ) + 1)
  have hb := (gm_integrable (n + 2)).const_mul 4
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (ha.sub' hb) (gm_integrable (n + 1))
  rw [integral_sub ha hb, integral_const_mul, integral_const_mul] at h
  linarith

private theorem gm_eval {f : ℝ → ℝ} {r : ℝ} (a b c d : ℝ)
    (hf : ∀ y, f y = a + b * y ^ 2 + c * y ^ 4 + d * y ^ 6)
    (hr : a + b / 4 + c * 3 / 16 + d * 15 / 64 = r) :
    (∫ y, f y * Real.exp (-2 * y ^ 2)) = √(π / 2) * r := by
  have he (y : ℝ) : f y * Real.exp (-2 * y ^ 2) =
      a * gm 0 y + b * gm 2 y + c * gm 4 y + d * gm 6 y := by
    rw [hf]
    simp only [gm]
    ring
  have ha := (gm_integrable 0).const_mul a
  have hb := (gm_integrable 2).const_mul b
  have hc := (gm_integrable 4).const_mul c
  have hd := (gm_integrable 6).const_mul d
  have h0 : (∫ y, gm 0 y) = √(π / 2) := by
    simpa only [gm, pow_zero, one_mul] using integral_gaussian 2
  have h2 := gm_step 0
  have h4 := gm_step 2
  have h6 := gm_step 4
  norm_num at h2 h4 h6
  simp_rw [he]
  rw [integral_add ((ha.fun_add hb).fun_add hc) hd, integral_add (ha.fun_add hb) hc,
    integral_add ha hb, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, h6, h4, h2, h0, ← hr]
  ring

theorem inc_gm :
    (∫ y : ℝ, (1+y^2/18000)*Real.exp (-2*y^2)) = √(π/2)*(1+1/72000) ∧
    (∫ y : ℝ, (1+y^2/18000)*(1+2*y^2)^2*Real.exp (-2*y^2)) =
      √(π/2)*(2.75+(1/4+4*3/16+4*15/64)/18000) ∧
    (∫ y : ℝ, (1+y^2/18000)*y^2*Real.exp (-2*y^2)) =
      √(π/2)*(1/4+3/(16*18000)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply gm_eval 1 (1/18000) 0 0
    · intro y; ring
    · norm_num
  · apply gm_eval 1 (4+1/18000) (4+4/18000) (4/18000)
    · intro y; ring
    · norm_num
  · apply gm_eval 0 1 (1/18000) 0
    · intro y; ring
    · norm_num

#print axioms inc_gm

end Karman.Wake
