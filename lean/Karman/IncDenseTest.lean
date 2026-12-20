import Karman.IncSixBound
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.Normalize

namespace Karman.Wake

/-- Smooth tests approximating every unit direction suffice for both incident
row estimates. Only the inner product bounds need to pass to the limit. -/
theorem inc_dense_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l S L : ℝ) (hl : 23.44 ≤ l) (hs : 0 ≤ S) (hL : 0 ≤ L) (f : E) (A : E →L[ℝ] E)
    (h : ∀ x : E, ‖x‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ y : E, ‖x-y‖ < ε ∧ ∃ b d z u : ℝ,
        z^2 + l^2*b^2 ≤ 1 ∧ d^2 ≤ b*z ∧ u^6 ≤ d^4*z^2 ∧
        |inner ℝ y f| ≤ u*S ∧ ∀ a, |inner ℝ y (A a)| ≤ u*L*‖a‖) :
    ‖f‖ ≤ 0.26*S ∧ ‖A‖ ≤ 0.26*L := by
  have tests (x : E) (hx : ‖x‖ = 1) (ε : ℝ) (hε : 0 < ε) :
      ∃ y : E, ‖x-y‖ < ε ∧ |inner ℝ y f| ≤ 0.26*S ∧
        ∀ a, |inner ℝ y (A a)| ≤ 0.26*L*‖a‖ := by
    obtain ⟨y, hy, b, d, z, u, he, hd, hu, hf, ha⟩ := h x hx ε hε
    have bound := inc_six_bound l b d z u hl he hd hu
    exact ⟨y, hy, hf.trans (mul_le_mul_of_nonneg_right bound hs), fun a =>
      (ha a).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound hL)
        (norm_nonneg a))⟩
  have dual (v : E) (C : ℝ) (hC : 0 ≤ C)
      (ht : ∀ x : E, ‖x‖ = 1 → ∀ ε : ℝ, 0 < ε →
        ∃ y : E, ‖x-y‖ < ε ∧ |inner ℝ y v| ≤ C) : ‖v‖ ≤ C := by
    by_cases hv : v = 0
    · rwa [hv, norm_zero]
    have hc : IsClosed {y : E | |inner ℝ y v| ≤ C} :=
      isClosed_le (continuous_id.inner (𝕜 := ℝ) continuous_const).abs continuous_const
    have hm : NormedSpace.normalize v ∈ closure {y : E | |inner ℝ y v| ≤ C} := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨y, hy, hy'⟩ := ht _ (NormedSpace.norm_normalize hv) ε hε
      exact ⟨y, hy', by rwa [dist_eq_norm]⟩
    rw [hc.closure_eq] at hm
    change |inner ℝ (NormedSpace.normalize v) v| ≤ C at hm
    rwa [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_mul_norm,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hv), abs_of_nonneg (norm_nonneg _)] at hm
  constructor
  · apply dual f _ (by positivity)
    intro x hx ε hε
    obtain ⟨y, hy, hf, _⟩ := tests x hx ε hε
    exact ⟨y, hy, hf⟩
  · refine A.opNorm_le_bound (by positivity) fun a => dual (A a) _ (by positivity) ?_
    intro x hx ε hε
    obtain ⟨y, hy, _, ha⟩ := tests x hx ε hε
    exact ⟨y, hy, ha a⟩

#print axioms inc_dense_test

end Karman.Wake
