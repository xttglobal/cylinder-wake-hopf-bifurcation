import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Continuity of the steady branch from compactness after applying the linearized operator. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- Pull back a convergent subsequence through the bounded inverse of `T`.
Uniqueness identifies its limit with the steady solution at `l`. -/
theorem steady_seq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (ht : Function.Bijective T) (a : ℝ → E) (l : ℝ)
    (hcompact : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 l) →
      ∃ (v : ℕ → ℕ) (y : F), StrictMono v ∧ Tendsto (fun n => T (a (u (v n)))) atTop (𝓝 y))
    (hunique : ∀ (u : ℕ → ℝ) (x : E), Tendsto u atTop (𝓝 l) →
      Tendsto (fun n => a (u n)) atTop (𝓝 x) → x = a l) : ContinuousAt a l := by
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr ht.1)
    (LinearMap.range_eq_top.mpr ht.2)
  change Tendsto a (𝓝 l) (𝓝 (a l))
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨v, y, hv, hy⟩ := hcompact u hu
  change Tendsto (fun n => e (a (u (v n)))) atTop (𝓝 y) at hy
  have hx : Tendsto (fun n => a (u (v n))) atTop (𝓝 (e.symm y)) := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      (e.symm.continuous.tendsto y).comp hy
  rw [hunique (u ∘ v) (e.symm y) (hu.comp hv.tendsto_atTop) hx] at hx
  exact ⟨v, hx⟩

#print axioms steady_seq

end Karman.Wake
