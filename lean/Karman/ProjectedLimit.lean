import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! The projected equation to second order along a signed branch. -/

open Filter
open scoped Topology

namespace Karman.Wake

/-- After division by the squared amplitude, replacing the three coefficients
of the projected equation by their limits leaves a residual tending to zero. -/
private theorem projected_coefficients {L W : ℝ → ℝ} {l w a c : ℝ} {m g : ℂ}
    {u v r : ℝ → ℂ}
    (hL : Tendsto (fun x => (L x - l) / x ^ 2) (𝓝[>] 0) (𝓝 a))
    (hW : Tendsto (fun x => (W x - w) / x ^ 2) (𝓝[>] 0) (𝓝 c))
    (hu : Tendsto u (𝓝[>] 0) (𝓝 (-m)))
    (hv : Tendsto v (𝓝[>] 0) (𝓝 Complex.I))
    (hr : Tendsto r (𝓝[>] 0) (𝓝 g))
    (eq : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (L x - l) • u x + (W x - w) • v x + x ^ 2 • r x = 0) :
    Tendsto (fun x : ℝ =>
      (x ^ 2 • g - (L x - l) • m + (W x - w) • Complex.I) / (x : ℂ) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hz : a • (-m) + c • Complex.I + g = 0 := by
    refine tendsto_nhds_unique (((hL.smul hu).add (hW.smul hv)).add hr) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eq, self_mem_nhdsWithin] with x he hx
    have hx₂ := pow_ne_zero 2 (show 0 < x from hx).ne'
    have h := congrArg (fun z : ℂ => (x ^ 2)⁻¹ • z) he.symm
    simpa only [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ hx₂, one_smul,
      div_eq_inv_mul] using h
  rw [smul_neg, add_comm _ g, ← add_assoc, ← sub_eq_add_neg] at hz
  have h := ((hL.smul_const m).const_sub g).add (hW.smul_const Complex.I)
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx₂ : (x : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (show 0 < x from hx).ne')
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, div_mul_eq_mul_div]
  rw [add_div, sub_div, mul_div_cancel_left₀ _ hx₂]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Project the signed branch equation against a left null functional. The
linear term factors through the parameter difference, while the quadratic
term contributes the derivative of the projected bilinear expression. -/
theorem projected_limit (N : E →L[ℝ] E →L[ℝ] F) (φ : F →L[ℝ] ℂ)
    (T : ℝ → E →L[ℝ] F) (B : E →L[ℝ] F) (L W : ℝ → ℝ) (P : ℝ → E)
    (l w a c : ℝ) (m : ℂ) (p : E)
    (hL : Tendsto (fun x => (L x - l) / x ^ 2) (𝓝[>] 0) (𝓝 a))
    (hW : Tendsto (fun x => (W x - w) / x ^ 2) (𝓝[>] 0) (𝓝 c))
    (h0 : L 0 = l) (hl : ContinuousAt L 0) (hp : HasDerivAt P p 0)
    (hT : DifferentiableAt ℝ T l)
    (hφ : ∀ y, φ (T l y) = 0) (hm : φ (deriv T l (P 0)) = -m)
    (hb : φ (B (P 0)) = Complex.I) (hn : φ (N (P 0) (P 0)) = 0)
    (eq : ∀ᶠ x in 𝓝[>] (0 : ℝ), T (L x) (P x) + (W x - w) • B (P x) +
      (x * L x) • N (P x) (P x) = 0) :
    let g := l • φ (N p (P 0) + N (P 0) p)
    Tendsto (fun x : ℝ =>
      (x ^ 2 • g - (L x - l) • m + (W x - w) • Complex.I) / (x : ℂ) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let Q := fun x => φ (N (P x) (P x))
  have hQ : HasDerivAt Q (φ (N p (P 0) + N (P 0) p)) 0 :=
    φ.hasFDerivAt.comp_hasDerivAt 0 ((N.hasFDerivAt.comp_hasDerivAt 0 hp).clm_apply hp)
  refine projected_coefficients (u := fun x => φ (dslope T l (L x) (P x)))
    (v := fun x => φ (B (P x))) (r := fun x => L x • dslope Q 0 x) hL hW ?_ ?_ ?_ ?_
  · apply Tendsto.mono_left _ nhdsWithin_le_nhds
    have ht := ((continuousAt_dslope_same.mpr hT).comp_of_eq hl h0).clm_apply hp.continuousAt
    simpa only [Function.comp_apply, h0, dslope_same, hm] using
      (φ.continuous.continuousAt.comp' ht).tendsto
  · apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa only [hb] using
      (φ.continuous.continuousAt.comp' (B.continuous.continuousAt.comp' hp.continuousAt)).tendsto
  · apply Tendsto.mono_left _ nhdsWithin_le_nhds
    have hc : ContinuousAt (fun x => L x • dslope Q 0 x) 0 :=
      hl.smul (continuousAt_dslope_same.mpr hQ.differentiableAt)
    simpa only [h0, dslope_same, hQ.deriv] using hc.tendsto
  filter_upwards [eq] with x he
  have ht : (L x - l) • φ (dslope T l (L x) (P x)) = φ (T (L x) (P x)) := by
    rw [← map_smul, ← smul_apply, sub_smul_dslope,
      sub_apply, map_sub, hφ, sub_zero]
  have hq : x • dslope Q 0 x = φ (N (P x) (P x)) := by
    simpa only [sub_zero, Q, hn] using sub_smul_dslope Q 0 x
  have hr : x ^ 2 • L x • dslope Q 0 x = (x * L x) • φ (N (P x) (P x)) := by
    rw [← hq, smul_smul, smul_smul, pow_two, mul_right_comm]
  rw [ht, hr]
  simpa only [map_add, map_smul, map_zero] using congrArg φ he

#print axioms projected_coefficients
#print axioms projected_limit

end Karman.Wake
