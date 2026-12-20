import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic

/-! Slopes in squared amplitude from limits along the signed branch. -/

open Filter
open scoped Topology

namespace Karman.Wake

/-- Pull back the difference quotient of the factored observable along the square. -/
theorem square_quotient {A L : ℝ → ℝ} {l l₂ : ℝ}
    (he : ∀ᶠ x in 𝓝 (0 : ℝ), L x = A (x ^ 2))
    (hA : A 0 = l) (hd : HasDerivAt A l₂ 0) :
    Tendsto (fun x => (L x - l) / x ^ 2) (𝓝[>] 0) (𝓝 l₂) := by
  have hsq : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).pow 2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_ne_zero 2 (show 0 < x from hx).ne'
  refine (hd.tendsto_slope.comp hsq).congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with x hx
  simp only [Function.comp_apply, slope_def_field, sub_zero, hA, hx]

/-- The projected residual is of smaller order than the squared amplitude, so its
quadratic coefficient vanishes. -/
theorem projected_slopes {L W : ℝ → ℝ} {l w l₂ w₂ : ℝ} {m g : ℂ}
    (hL : Tendsto (fun x => (L x - l) / x ^ 2) (𝓝[>] 0) (𝓝 l₂))
    (hW : Tendsto (fun x => (W x - w) / x ^ 2) (𝓝[>] 0) (𝓝 w₂))
    (h : Tendsto (fun x : ℝ =>
      (x ^ 2 • g - (L x - l) • m + (W x - w) • Complex.I) / (x : ℂ) ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    g - l₂ • m + w₂ • Complex.I = 0 := by
  refine tendsto_nhds_unique ?_ h
  refine (((hL.smul_const m).const_sub g).add (hW.smul_const Complex.I)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx₂ : (x : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (show 0 < x from hx).ne')
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, div_mul_eq_mul_div]
  rw [add_div, sub_div, mul_div_cancel_left₀ _ hx₂]

#print axioms square_quotient
#print axioms projected_slopes

end Karman.Wake
