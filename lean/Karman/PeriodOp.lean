import Karman.Statement
import Mathlib.Analysis.Analytic.Constructions

/-! # Analyticity of a periodic operator along a steady branch -/

namespace Karman.Wake

open MeasureTheory Set Filter
open scoped Topology

/-- Finite sums of continuous linear images of the velocity coordinates give an
analytic operator family after multiplication by the parameter and translation. -/
theorem period_op {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : ℝ) (b : ℝ → Flow) (l : ℝ) (T : ℝ → F)
    (data : ∃ (A B : F) (s : Finset ℕ) (f : ℕ → ℝ → F),
      (∀ k ∈ s, let c := fun t => (Xcoords q (b t).vel)[k]?.getD (1, 0)
        ∃ hp : 1 ≤ ENNReal.ofReal (c l).1, letI : Fact (1 ≤ ENNReal.ofReal (c l).1) := ⟨hp⟩
        ∃ L : Lp ℝ (.ofReal (c l).1) dx →L[ℝ] F,
          ∀ᶠ t in 𝓝 l, f k t = L (LpRep (c l).1 (c t).2)) ∧
      (∀ᶠ t in 𝓝 l, T t = A + t • (B + ∑ k ∈ s, f k t)))
    (ha : AnalyticFlow q b l) : AnalyticAt ℝ T l := by
  obtain ⟨A, B, s, f, hf, hT⟩ := data
  have hsum : AnalyticAt ℝ (fun t => ∑ k ∈ s, f k t) l := by
    refine Finset.analyticAt_fun_sum s fun k hk => ?_
    let c := fun t => (Xcoords q (b t).vel)[k]?.getD (1, 0)
    obtain ⟨hp, h⟩ := hf k hk
    letI : Fact (1 ≤ ENNReal.ofReal (c l).1) := ⟨hp⟩
    obtain ⟨L, he⟩ := h
    obtain ⟨_, hc⟩ := ha.2 k
    exact ((L.analyticAt _).comp hc).congr (he.mono fun _ ht => ht.symm)
  have h : AnalyticAt ℝ (fun t : ℝ => A + t • (B + ∑ k ∈ s, f k t)) l :=
    analyticAt_const.add (analyticAt_id.smul (analyticAt_const.add hsum))
  exact h.congr (hT.mono fun _ ht => ht.symm)

#print axioms period_op

end Karman.Wake
