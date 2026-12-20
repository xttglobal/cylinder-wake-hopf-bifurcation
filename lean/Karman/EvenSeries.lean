import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Analytic dependence on the square of the amplitude in Galdi's parity conclusion. -/

open Filter FormalMultilinearSeries
open scoped Topology NNReal ENNReal

namespace Karman.Wake

/-- A locally even real analytic function factors analytically through the square. -/
theorem square_analytic {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0)
    (he : ∀ᶠ x in 𝓝 (0 : ℝ), f (-x) = f x) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ x in 𝓝 (0 : ℝ), g (x ^ 2) = f x := by
  obtain ⟨p, hp⟩ := ha
  let q := ofScalars ℝ (fun n => p.coeff (2 * n))
  -- Absolute convergence at r passes to the even terms at r².
  obtain ⟨r, hr, hrp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  have hrad : (↑(r ^ 2) : ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_summable_norm
    have hs := (p.summable_norm_mul_pow hrp).comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    simpa only [Function.comp_def, q, norm_apply_eq_norm_coef, coeff_ofScalars,
      NNReal.coe_pow, pow_mul] using hs
  have hq := q.hasFPowerSeriesOnBall
    (lt_of_lt_of_le (ENNReal.coe_pos.mpr (pow_pos (ENNReal.coe_pos.mp hr) 2)) hrad)
  refine ⟨q.sum, hq.analyticAt, ?_⟩
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, neg_zero] using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  have hsq : Tendsto (fun x : ℝ => x ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, zero_pow (two_ne_zero' ℕ)] using (tendsto_id (x := 𝓝 (0 : ℝ))).pow 2
  have hs := hasFPowerSeriesAt_iff.mp hp
  have ht := hasFPowerSeriesAt_iff.mp hq.hasFPowerSeriesAt
  filter_upwards [he, hs, hneg.eventually hs, hsq.eventually ht] with x hex hx hmx hxq
  simp only [zero_add, hex] at hx hmx hxq
  -- Adding the two expansions cancels the odd terms and doubles the even ones.
  let a := fun n : ℕ => x ^ n • p.coeff n + (-x) ^ n • p.coeff n
  have ha' : HasSum a (q.sum (x ^ 2) + q.sum (x ^ 2) + 0) := by
    apply HasSum.even_add_odd
    · simpa only [a, q, coeff_ofScalars, pow_mul, neg_sq] using hxq.add hxq
    · simp only [a, pow_add, pow_one, pow_mul, neg_sq, mul_neg, neg_smul, add_neg_cancel]
      exact hasSum_zero
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  simpa only [two_mul, add_zero] using ha'.unique (hx.add hmx)

#print axioms square_analytic

end Karman.Wake
