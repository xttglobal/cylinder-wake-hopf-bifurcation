import Karman.Statement
import Mathlib.Analysis.Analytic.Constructions

/-! # Analyticity of the flow from affine coordinates of an analytic branch -/

namespace Karman.Wake

open MeasureTheory Filter
open scoped Topology

/-- An Lᵖ coordinate locally given by a continuous affine map of an analytic branch. -/
theorem analytic_coord {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℝ → X) (l : ℝ) (ha : AnalyticAt ℝ a l)
    (p : ℝ) (f : ℝ → Point → ℝ)
    (hc : ∃ hp : 1 ≤ ENNReal.ofReal p, letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp⟩
          ∃ (c : Lp ℝ (.ofReal p) dx) (L : X →L[ℝ] Lp ℝ (.ofReal p) dx),
            ∀ᶠ t in 𝓝 l, LpRep p (f t) = c + L (a t)) :
    AnalyticLp p f l := by
  obtain ⟨hp, h⟩ := hc
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp⟩
  obtain ⟨c, L, he⟩ := h
  refine ⟨hp, ?_⟩
  have hL := (analyticAt_const (v := c)).add ((L.analyticAt _).comp ha)
  exact hL.congr (he.mono fun _ ht => ht.symm)

/-- Apply the coordinate criterion to the pressure gradient and all velocity coordinates. -/
theorem analytic_coords {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℝ → X) (l : ℝ) (ha : AnalyticAt ℝ a l) (q : ℝ) (b : ℝ → Flow)
    (hpr : ∀ i, ∃ hp : 1 ≤ ENNReal.ofReal q, letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨hp⟩
      ∃ (c : Lp ℝ (.ofReal q) dx) (L : X →L[ℝ] Lp ℝ (.ofReal q) dx),
        ∀ᶠ t in 𝓝 l, LpRep q (fun x => (b t).pr.grad x i) = c + L (a t))
    (hvel : ∀ k : ℕ, let coord := fun t => (Xcoords q (b t).vel)[k]?.getD (1, 0)
      ∃ hp : 1 ≤ ENNReal.ofReal (coord l).1, letI : Fact (1 ≤ ENNReal.ofReal (coord l).1) := ⟨hp⟩
      ∃ (c : Lp ℝ (.ofReal (coord l).1) dx) (L : X →L[ℝ] Lp ℝ (.ofReal (coord l).1) dx),
        ∀ᶠ t in 𝓝 l, LpRep (coord l).1 (coord t).2 = c + L (a t)) :
    AnalyticFlow q b l := by
  constructor
  · intro i
    exact analytic_coord a l ha q (fun t x => (b t).pr.grad x i) (hpr i)
  · intro k
    let coord := fun t => (Xcoords q (b t).vel)[k]?.getD (1, 0)
    exact analytic_coord a l ha (coord l).1 (fun t => (coord t).2) (hvel k)

#print axioms analytic_coord
#print axioms analytic_coords

end Karman.Wake
