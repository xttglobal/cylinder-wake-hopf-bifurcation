import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Linarith

/-! # Completeness of the two-component wake box -/

namespace Karman.Wake

/-- Each component bound persists at closure points by the triangle inequality at the center. -/
theorem wake_box {G : Type} [MetricSpace G] [CompleteSpace G]
    (U V : G → G → ℝ) (o : G)
    (hd : ∀ x y, dist x y = max (50 * U x y) (V x y))
    (hu : ∀ x y, 0 ≤ U x y) (hv : ∀ x y, 0 ≤ V x y)
    (hU : ∀ x y, U x o ≤ U x y + U y o) (hV : ∀ x y, V x o ≤ V x y + V y o) :
    let s := {x | U x o ≤ 0.0000000133 ∧ V x o ≤ 0.00000087}
    IsComplete s ∧ o ∈ s := by
  intro s
  have hdist (x y : G) : U x y ≤ dist x y ∧ V x y ≤ dist x y := by
    have h := max_le_iff.mp (hd x y).ge
    exact ⟨by linarith only [h.1, hu x y], h.2⟩
  constructor
  · apply IsClosed.isComplete
    apply isClosed_of_closure_subset
    intro x hx
    have hnear := Metric.mem_closure_iff.mp hx
    constructor
    · apply le_of_not_gt
      intro h
      obtain ⟨y, ⟨hy, _⟩, hxy⟩ := hnear _ (sub_pos.mpr h)
      linarith only [hU x y, (hdist x y).1, hy, hxy]
    · apply le_of_not_gt
      intro h
      obtain ⟨y, ⟨_, hy⟩, hxy⟩ := hnear _ (sub_pos.mpr h)
      linarith only [hV x y, (hdist x y).2, hy, hxy]
  · have h := hdist o o
    rw [dist_self] at h
    have h₁ := le_antisymm h.1 (hu o o)
    have h₂ := le_antisymm h.2 (hv o o)
    change U o o ≤ 0.0000000133 ∧ V o o ≤ 0.00000087
    norm_num [h₁, h₂]

/-- Rescaling the first coordinate gives the required weights in the product metric. -/
theorem wake_product (A B : Type) [MetricSpace A] [MetricSpace B] (o : A × B) :
    let U := fun x y : A × B => dist x.1 y.1 / 50
    let V := fun x y : A × B => dist x.2 y.2
    (∀ x y, dist x y = max (50 * U x y) (V x y)) ∧
    (∀ x y, 0 ≤ U x y) ∧ (∀ x y, 0 ≤ V x y) ∧
    (∀ x y, U x o ≤ U x y + U y o) ∧ (∀ x y, V x o ≤ V x y + V y o) := by
  dsimp only
  refine ⟨?_, fun _ _ => div_nonneg dist_nonneg (by norm_num), fun _ _ => dist_nonneg,
    ?_, fun x y => dist_triangle x.2 y.2 o.2⟩
  · intro x y
    rw [Prod.dist_eq, mul_div_cancel₀ _ (by norm_num : (50 : ℝ) ≠ 0)]
  · intro x y
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle x.1 y.1 o.1) (by norm_num)

#print axioms wake_box
#print axioms wake_product

end Karman.Wake
