import Mathlib.Analysis.Normed.Operator.Basic

/-! Compact approximation of the quadratic steady remainder by restriction. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- The continuous image of the compact set of restrictions supplies the approximants. -/
theorem steady_restrict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Type} [TopologicalSpace W]
    (N : E →L[ℝ] E →L[ℝ] F) (a : ℝ → E) (l : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (G : Set W) (R : E → W) (P : W → F),
      IsCompact G ∧ ContinuousOn P G ∧
        ∀ᶠ t in 𝓝 l, R (a t - a l) ∈ G ∧
          ‖N (a t - a l) (a t - a l) - P (R (a t - a l))‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set F, IsCompact K ∧
      ∀ᶠ t in 𝓝 l, ∃ x ∈ K, dist (N (a t - a l) (a t - a l)) x < ε := by
  intro ε hε
  obtain ⟨G, R, P, hG, hP, ht⟩ := h ε hε
  refine ⟨P '' G, hG.image_of_continuousOn hP, ?_⟩
  filter_upwards [ht] with t htr
  refine ⟨P (R (a t - a l)), Set.mem_image_of_mem P htr.1, ?_⟩
  rw [dist_eq_norm]
  exact htr.2

#print axioms steady_restrict

end Karman.Wake
