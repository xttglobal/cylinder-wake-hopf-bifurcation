import Karman.JetSmall

namespace Karman.Wake
open JetData

/-- Recover the stress and trial bounds from the grid, reversing the order
of the two modes to read off the trial columns. -/
theorem grid_cols {E : Type} [NormedAddCommGroup E] (r₀ v₀ : ℕ → ℕ → E)
    (h : ∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖r₀ k i‖ ≤ 1.00000001 * rr k i ∧ ‖v₀ (1-k) j‖ ≤ 1.00000001 * vv (1-k) j ∧
      (j = 0 → vv (1-k) j ≤ 1.000000001 * ‖v₀ (1-k) j‖)) :
    (∀ k ≤ 1, ∀ i ∈ Finset.range 13, ‖r₀ k i‖ ≤ 1.00000001 * rr k i) ∧
    (∀ k ≤ 1, ∀ j ∈ Finset.range 6, ‖v₀ k j‖ ≤ 1.00000001 * vv k j) ∧
    (∀ k ≤ 1, vv k 0 ≤ 1.000000001 * ‖v₀ k 0‖ ∧ dv k 0 ≤ vv k 0 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk i hi
    exact (h k hk i hi 0 (by decide)).1
  · intro k hk j hj
    simpa only [Nat.sub_sub_self hk] using (h (1-k) (Nat.sub_le _ _) 0 (by decide) j hj).2.1
  · intro k hk
    refine ⟨?_, jet_small k hk⟩
    simpa only [Nat.sub_sub_self hk] using
      (h (1-k) (Nat.sub_le _ _) 0 (by decide) 0 (by decide)).2.2 rfl

#print axioms grid_cols
end Karman.Wake
