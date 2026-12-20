import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-! A certified sign change and a positive real slope locate a unique crossing. -/

namespace Karman.Wake

/-- Real projection commutes with differentiation along the real parameter. -/
theorem crossing_deriv_re {μ : ℝ → ℂ} {l : ℝ} (hd : DifferentiableAt ℝ μ l) :
    deriv (fun t => (μ t).re) l = (deriv μ l).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt l hd.hasDerivAt).deriv

/-- The bracket contains a transverse zero, with its sign determined on the full interval. -/
theorem crossing_unique {μ : ℝ → ℂ}
    (hd : ∀ l ∈ Set.Icc (23.4608 : ℝ) 23.4671, DifferentiableAt ℝ μ l)
    (hs : ∀ l ∈ Set.Icc (23.4608 : ℝ) 23.4671, 0.007 < (deriv μ l).re)
    (hlo : (μ 23.463916).re < 0) (hhi : 0 < (μ 23.464021).re) :
    StrictMonoOn (fun l => (μ l).re) (Set.Icc 23.4608 23.4671) ∧
    ∃ l ∈ Set.Ioo (23.463916 : ℝ) 23.464021, (μ l).re = 0 ∧
      (∀ t ∈ Set.Icc (23.4608 : ℝ) 23.4671, (μ t).re = 0 ↔ t = l) ∧
      (∀ t ∈ Set.Icc (23.4608 : ℝ) 23.4671, 0 < (μ t).re ↔ l < t) ∧
      (deriv μ l).re ≠ 0 := by
  have hc : ContinuousOn (fun t => (μ t).re) (Set.Icc 23.4608 23.4671) :=
    fun t ht => (Complex.continuous_re.continuousAt.comp (hd t ht).continuousAt).continuousWithinAt
  have hp : ∀ t ∈ Set.Icc (23.4608 : ℝ) 23.4671, 0 < (deriv μ t).re :=
    fun t ht => lt_trans (by norm_num : (0 : ℝ) < 0.007) (hs t ht)
  have hm : StrictMonoOn (fun t => (μ t).re) (Set.Icc 23.4608 23.4671) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_
    intro t ht
    rw [crossing_deriv_re (hd t (interior_subset ht))]
    exact hp t (interior_subset ht)
  have hab : (23.463916 : ℝ) ≤ 23.464021 := by norm_num
  have hsub : Set.Icc (23.463916 : ℝ) 23.464021 ⊆ Set.Icc 23.4608 23.4671 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  obtain ⟨l, hl, hz⟩ := intermediate_value_Icc hab (hc.mono hsub)
    (show (0 : ℝ) ∈ Set.Icc (μ 23.463916).re (μ 23.464021).re from ⟨hlo.le, hhi.le⟩)
  have hlJ := hsub hl
  refine ⟨hm, l, ⟨?_, ?_⟩, hz, ?_, ?_, (hp l hlJ).ne'⟩
  · apply (hm.lt_iff_lt (hsub (Set.left_mem_Icc.mpr hab)) hlJ).mp
    simpa only [hz] using hlo
  · apply (hm.lt_iff_lt hlJ (hsub (Set.right_mem_Icc.mpr hab))).mp
    simpa only [hz] using hhi
  · intro t ht
    simpa only [hz] using hm.eq_iff_eq ht hlJ
  · intro t ht
    simpa only [hz] using hm.lt_iff_lt hlJ ht

#print axioms crossing_deriv_re
#print axioms crossing_unique

end Karman.Wake
