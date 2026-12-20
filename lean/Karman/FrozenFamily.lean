import Karman.FrozenRoot

/-! # The selected zero on a closed parameter disc -/

namespace Karman.Wake

open Filter Metric
open scoped Topology

noncomputable def frozenSelection (f : ℂ → ℂ → ℂ) := fun z => selected (f z)

/-- The implicit derivative at the centre and uniform control of the selected
zero on the whole parameter disc, including its boundary. -/
theorem frozen_family {l : ℂ} {f : ℂ → ℂ → ℂ} {A : ℂ} (ha : 0.0000167 < ‖A‖)
    (h : ∀ᶠ z in 𝓝ˢ (closedBall l 0.014), DifferentiableOn ℂ (f z) (closedBall 0 1) ∧
      ∀ t ∈ closedBall (0 : ℂ) 1, ‖f z t - A * t‖ < 0.110 * ‖A‖)
    (c : ℂ → ℂ)
    (hd : ∀ z ∈ closedBall l 0.014, ∃ d : (ℂ × ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (Function.uncurry f) d (z, selected (f z)) ∧
      ∀ x, d x = x.1 * c z + deriv (f z) (selected (f z)) * x.2) :
    HasDerivAt (frozenSelection f) (-c l / deriv (f l) (selected (f l))) l ∧
    DifferentiableOn ℂ (frozenSelection f) (closedBall l 0.014) ∧
    ∀ z ∈ closedBall l 0.014, ‖frozenSelection f z‖ ≤ 0.110 ∧ f z (frozenSelection f z) = 0 := by
  have hroot (z : ℂ) (hz : z ∈ closedBall l 0.014) :
      ‖frozenSelection f z‖ < 0.110 ∧ f z (frozenSelection f z) = 0 ∧
      HasDerivAt (frozenSelection f) (-c z / deriv (f z) (selected (f z))) z := by
    obtain ⟨d, hder, he⟩ := hd z hz
    exact frozen_implicit (j := f) (b := c z) ha (h.filter_mono (nhds_le_nhdsSet hz)) d hder he
  exact ⟨(hroot l (mem_closedBall_self (by norm_num))).2.2,
    fun z hz => (hroot z hz).2.2.differentiableAt.differentiableWithinAt,
    fun z hz => ⟨(hroot z hz).1.le, (hroot z hz).2.1⟩⟩

#print axioms frozen_family

end Karman.Wake
