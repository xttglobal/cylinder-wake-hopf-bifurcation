import Karman.JetSpeed

/-! # Crossing speed from a derivative along the selected path -/

namespace Karman.Wake
open Filter Metric
open scoped Topology

/-- A derivative of the selected root along the real parameter suffices for transversality. -/
theorem speed_path {j : ℝ → ℂ → ℂ} {l : ℝ} {A c dj : ℂ}
    (hl : l ∈ J) (ha : 0.0000167 < ‖A‖)
    (hdisc : ∀ᶠ x in 𝓝 l, DifferentiableOn ℂ (j x) (closedBall 0 1) ∧
       ∀ z ∈ closedBall (0 : ℂ) 1, ‖j x z - A * z‖ < 0.068 * ‖A‖)
    (hsel : HasDerivAt (fun x => selected (j x)) (-(c+dj) / deriv (j l) (selected (j l))) l)
    (u : ℂ → ℂ) (hu : u l = selected (j l))
    (hu' : HasDerivAt u (-c / deriv (j l) (selected (j l))) (l : ℂ))
    (huD : DifferentiableOn ℂ u (closedBall (l : ℂ) 0.014))
    (huB : ∀ z ∈ closedBall (l : ℂ) 0.014, ‖u z‖ ≤ 0.110)
    (hb : ‖dj‖ ≤ LC * 0.000042) :
    DifferentiableAt ℝ (tracked j) l ∧ 0.007 < (deriv (tracked j) l).re ∧
    deriv (j l) (selected (j l)) *
      (deriv (tracked j) l - refSpeed l - deriv (frozenError u) (l : ℂ)) =
      -(l : ℂ) / LC * T0 * dj := by
  obtain ⟨hj, hj'⟩ := hdisc.self_of_nhds
  obtain ⟨_, _, hn, hloss, _⟩ := jet_root ha hj hj'
  obtain ⟨hdiff, hmove⟩ := speed_split hn hsel (frozenError u) u hu hu' EventuallyEq.rfl
  refine ⟨hdiff, positive_speed hl (coarse_speed_error (frozenError u) (frozen_diff huD)
    ?_ (moving_speed hl ha hloss hb hmove)), hmove⟩
  have hmax : 23.4671 + 0.014 ≤ LC + 0.03901 := by
    simp only [LC, ← Rat.cast_ofScientific (K := ℝ), ← Rat.cast_add (α := ℝ), Rat.cast_le]
    decide +kernel
  exact fun z h => frozen_bound hl h ((add_le_add hl.2 le_rfl).trans hmax)
    (huB z (sphere_subset_closedBall h))

#print axioms speed_path

end Karman.Wake
