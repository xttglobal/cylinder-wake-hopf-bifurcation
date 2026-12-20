import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences

/-! Compact approximation of the nonlinear steady remainder. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- If the remainder is eventually arbitrarily close to a compact set that may
depend on the accuracy, it has a convergent subsequence along every approach to `l`. -/
theorem steady_finite {F : Type} [MetricSpace F] [CompleteSpace F]
    (d : ℝ → F) (l : ℝ)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ K : Set F, IsCompact K ∧
      ∀ᶠ t in 𝓝 l, ∃ x ∈ K, dist (d t) x < ε) :
    ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 l) →
      ∃ (v : ℕ → ℕ) (y : F), StrictMono v ∧ Tendsto (fun n => d (u (v n))) atTop (𝓝 y) := by
  intro u hu
  have hb : TotallyBounded (Set.range (d ∘ u)) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨K, hK, hnear⟩ := hc (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually hnear)
    obtain ⟨S, hS, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 2) (half_pos hε)
    -- Adjoin the initial terms to the finite net covering the tail.
    refine ⟨_, hS.union ((Set.finite_lt_nat N).image (d ∘ u)), ?_⟩
    rintro _ ⟨n, rfl⟩
    apply Set.mem_iUnion₂.mpr
    rcases lt_or_ge n N with hn | hn
    · exact ⟨d (u n), Or.inr ⟨n, hn, rfl⟩, Metric.mem_ball_self hε⟩
    obtain ⟨x, hx, hdx⟩ := hN n hn
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hcover hx)
    refine ⟨z, Or.inl hz, Metric.mem_ball.mpr ?_⟩
    calc
      dist (d (u n)) z ≤ dist (d (u n)) x + dist x z := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdx (Metric.mem_ball.mp hxz)
      _ = ε := add_halves ε
  have hcompact := (totallyBounded_closure.mpr hb).isCompact_of_isClosed isClosed_closure
  obtain ⟨y, _, v, hv, hy⟩ := hcompact.tendsto_subseq (x := d ∘ u)
    (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨v, y, hv, hy⟩

#print axioms steady_finite

end Karman.Wake
