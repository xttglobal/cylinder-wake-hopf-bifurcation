import Mathlib.Analysis.Normed.Operator.Basic

/-! Subsequential convergence of the linearized steady branch. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- The locally bounded term vanishes with the parameter difference, so a convergent
subsequence of the remainder gives one for the image of the branch under `T`. -/
theorem steady_compact {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (a : ℝ → E) (l : ℝ) (r d : ℝ → F)
    (hb : ∃ C : ℝ, ∀ᶠ s in 𝓝 l, ‖r s‖ ≤ C)
    (hc : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 l) →
      ∃ (v : ℕ → ℕ) (y : F), StrictMono v ∧ Tendsto (fun n => d (u (v n))) atTop (𝓝 y))
    (he : ∀ᶠ s in 𝓝 l, T (a s - a l) = (l - s) • r s - l • d s) :
    ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 l) →
      ∃ (v : ℕ → ℕ) (y : F), StrictMono v ∧
        Tendsto (fun n => T (a (u (v n)))) atTop (𝓝 y) := by
  intro u hu
  obtain ⟨C, hC⟩ := hb
  obtain ⟨v, y, hv, hy⟩ := hc u hu
  have huv : Tendsto (fun n => u (v n)) atTop (𝓝 l) := hu.comp hv.tendsto_atTop
  have hz : Tendsto (fun n => (l - u (v n)) • r (u (v n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => ‖l - u (v n)‖ * C) ?_ ?_
    · filter_upwards [huv.eventually hC] with n hn
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    · simpa only [sub_self, norm_zero, zero_mul] using (huv.const_sub l).norm.mul_const C
  refine ⟨v, 0 - l • y + T (a l), hv, ((hz.sub (hy.const_smul l)).add_const (T (a l))).congr' ?_⟩
  filter_upwards [huv.eventually he] with n hn
  rw [← hn, map_sub, sub_add_cancel]

#print axioms steady_compact

end Karman.Wake
