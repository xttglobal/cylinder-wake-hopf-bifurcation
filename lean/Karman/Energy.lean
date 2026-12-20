import Karman.Statement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Defs

/-! The energy derivative in squared amplitude for the periodic wake. -/

open Filter
open scoped Topology

namespace Karman.Wake

/-- Extend the observed energy to negative squared amplitudes by the tangent line.
The extension supplies a two-sided derivative for the local change of parameter. -/
theorem energy_derivative {P : ℝ → Oscillation} {p : ℝ} (h0 : K (P 0) = 0)
    (h : Tendsto (fun s => K (P s)/s) (𝓝[>] 0) (𝓝 (p^2/4))) :
    ∃ E : ℝ → ℝ, E 0 = 0 ∧ HasDerivAt E (p^2/4) 0 ∧
       ∀ᶠ s in 𝓝[≥] (0:ℝ), K (P s) = E s := by
  let E := fun s : ℝ => if 0 ≤ s then K (P s) else p^2/4 * s
  have hE : E 0 = 0 := by simp [E, h0]
  refine ⟨E, hE, hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨?_, ?_⟩, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s < 0 := hs
    rw [slope_def_field, hE, sub_zero, sub_zero]
    simp only [E, if_neg hs'.not_ge, mul_div_cancel_right₀ _ hs'.ne]
  · refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [slope_def_field, hE, sub_zero, sub_zero]
    simp only [E, if_pos hs'.le]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (if_pos (show 0 ≤ s from hs)).symm

/-- The first real harmonic has squared spacetime norm `π * p²`. Evaluate the
amplitude difference quotient at `√s` before squaring its norm to recover `K/s`. -/
theorem energy_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : ℝ → Oscillation} {V : ℝ → H} {v : H} {p : ℝ}
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), K (P s) = ‖V (Real.sqrt s)‖^2/(4*Real.pi))
    (hv : V 0 = 0) (hd : HasDerivAt V v 0) (hn : ‖v‖^2 = Real.pi*p^2) :
    Tendsto (fun s => K (P s)/s) (𝓝[>] 0) (𝓝 (p^2/4)) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hnear := Real.continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at hnear
      exact hnear.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.sqrt_pos.mpr hs
  have hquot : Tendsto (fun t : ℝ => t⁻¹ • V t) (𝓝[>] 0) (𝓝 v) := by
    simpa only [zero_add, hv, sub_zero] using hd.tendsto_slope_zero_right
  have hnorm := ((hquot.comp hsqrt).norm.pow 2).div_const (4*Real.pi)
  have hvnorm : ‖v‖^2/(4*Real.pi) = p^2/4 := by
    rw [hn, mul_comm 4 Real.pi, mul_div_mul_left _ _ Real.pi_ne_zero]
  rw [hvnorm] at hnorm
  refine hnorm.congr' ?_
  filter_upwards [he, self_mem_nhdsWithin] with s hs hp
  have hsp : 0 < s := hp
  simp only [Function.comp_apply, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg s), mul_pow, inv_pow, Real.sq_sqrt hsp.le, hs]
  rw [← div_eq_inv_mul, div_right_comm]

#print axioms energy_derivative
#print axioms energy_limit

end Karman.Wake
