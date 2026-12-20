import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Compactness.Compact

namespace Karman.Wake
open Filter
open scoped Topology

/-- Decay at infinity is uniform on a compact parameter set when nearby
parameters give uniformly close fields outside the disc of radius two. -/
theorem uniform_wake {X E : Type} [NormedAddCommGroup E] (r : X → ℝ) (u : ℝ → X → E)
    (I : Set ℝ) (hI : IsCompact I)
    (h : ∀ t ∈ I, Tendsto (u t) (comap r atTop) (𝓝 0))
    (hc : ∀ t ∈ I, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 t, ∀ x, 2 < r x → ‖u s x - u t x‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ t ∈ I, ∀ x, R < r x → ‖u t x‖ < ε := by
  intro ε hε
  apply hI.induction_on (p := fun S => ∃ R : ℝ, ∀ t ∈ S, ∀ x, R < r x → ‖u t x‖ < ε)
  · exact ⟨0, by simp⟩
  · rintro S T hST ⟨R, hR⟩
    exact ⟨R, fun t ht => hR t (hST ht)⟩
  · rintro S T ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨max A B, fun t ht x hx => ?_⟩
    rcases ht with ht | ht
    · exact hA t ht x (max_lt_iff.mp hx).1
    · exact hB t ht x (max_lt_iff.mp hx).2
  · intro t ht
    have htail := NormedAddGroup.tendsto_nhds_zero.mp (h t ht) (ε / 2) (half_pos hε)
    obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp htail)
    refine ⟨{s | ∀ x, 2 < r x → ‖u s x - u t x‖ < ε / 2},
      mem_nhdsWithin_of_mem_nhds (hc t ht _ (half_pos hε)), max 2 R, ?_⟩
    intro s hs x hx
    obtain ⟨hx₂, hxR⟩ := max_lt_iff.mp hx
    calc
      ‖u s x‖ ≤ ‖u s x - u t x‖ + ‖u t x‖ := norm_le_norm_sub_add _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hs x hx₂) (hR (r x) hxR.le x rfl)
      _ = ε := add_halves ε

#print axioms uniform_wake
end Karman.Wake
