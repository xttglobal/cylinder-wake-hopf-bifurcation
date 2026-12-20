import Karman.Statement
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Pressure orthogonality passes to the L² closure of the test fields. -/

namespace Karman.Wake
open MeasureTheory

private theorem pressure_pair_bound {f g : Field ℂ} (hf : MemLp f 2 dx) (hg : MemLp g 2 dx) :
    ‖∫ x, star (f x 0) * g x 0 + star (f x 1) * g x 1 ∂dx‖ ≤
    lpNorm f 2 dx * (lpNorm g 2 dx + lpNorm g 2 dx) := by
  have hi : Integrable (fun x => ‖f x‖ * ‖g x‖) dx := hf.norm.integrable_mul hg.norm
  have hc : (∫ x, ‖f x‖ * ‖g x‖ ∂dx) ≤ lpNorm f 2 dx * lpNorm g 2 dx := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf.1,
        lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hg.1]
    simpa only [ENNReal.toReal_ofNat, one_div] using
      integral_mul_norm_le_Lp_mul_Lq (f := f) (g := g) (μ := dx) Real.HolderConjugate.two_two
        (by simpa only [ENNReal.ofReal_ofNat] using hf)
        (by simpa only [ENNReal.ofReal_ofNat] using hg)
  rw [mul_add]
  refine (norm_integral_le_of_norm_le (hi.fun_add hi) ?_).trans ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    have h (i : Idx) : ‖star (f x i) * g x i‖ ≤ ‖f x‖ * ‖g x‖ := by
      rw [norm_mul, norm_star]
      exact mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ i) (norm_nonneg _) (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add (h 0) (h 1))
  · rw [integral_add hi hi]
    exact add_le_add hc hc

theorem limit_pressure {v : Field ℂ} {p : Pressure ℂ} (hv : H₂ v) (hp : D1 2 p)
    (ht : ∀ φ : Field ℂ, Test φ →
      (∫ x, star (φ x 0) * p.grad x 0 + star (φ x 1) * p.grad x 1 ∂dx) = 0) :
    (∫ x, star (v x 0) * p.grad x 0 + star (v x 1) * p.grad x 1 ∂dx) = 0 := by
  have hg : MemLp p.grad 2 dx := by simpa only [ENNReal.ofReal_ofNat] using hp.2
  let B (f : Field ℂ) (x : Point) := star (f x 0) * p.grad x 0 + star (f x 1) * p.grad x 1
  have hi {f : Field ℂ} (hf : MemLp f 2 dx) : Integrable (B f) dx :=
    ((hf.eval 0).star.integrable_mul (hg.eval 0)).add
      ((hf.eval 1).star.integrable_mul (hg.eval 1))
  change (∫ x, B v x ∂dx) = 0
  by_contra h
  let C := lpNorm p.grad 2 dx + lpNorm p.grad 2 dx
  have hC : 0 < C + 1 := add_pos_of_nonneg_of_pos (add_nonneg lpNorm_nonneg lpNorm_nonneg) zero_lt_one
  obtain ⟨φ, hφ, hsmall⟩ := hv.2 (‖∫ x, B v x ∂dx‖ / (C + 1))
    (div_pos (norm_pos_iff.mpr h) hC)
  have hm : MemLp φ 2 dx := by
    unfold dx
    exact hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have he : (∫ x, B (v - φ) x ∂dx) = ∫ x, B v x ∂dx := by
    have hb : B (v - φ) = B v - B φ := by
      funext x
      simp only [B, Pi.sub_apply, star_sub, sub_mul, sub_add_sub_comm]
    rw [hb, integral_sub' (hi hv.1) (hi hm), show (∫ x, B φ x ∂dx) = 0 from ht φ hφ, sub_zero]
  have hbound : ‖∫ x, B (v - φ) x ∂dx‖ ≤ lpNorm (v - φ) 2 dx * C :=
    pressure_pair_bound (hv.1.sub hm) hg
  rw [he] at hbound
  exact (not_lt_of_ge (hbound.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) lpNorm_nonneg)))
    ((lt_div_iff₀ hC).mp hsmall)

#print axioms limit_pressure

end Karman.Wake
