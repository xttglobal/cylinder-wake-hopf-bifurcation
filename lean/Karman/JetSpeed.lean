import Karman.JetImplicit
import Karman.SpeedSplit
import Karman.JetData

/-! # Differentiation at a real centre and rescaling the two complex discs -/
namespace Karman.Wake
open Filter Metric Set
open scoped Topology

noncomputable def frozenError (u : ℂ → ℂ) (z : ℂ) := z / LC * T0 * u z

private theorem parameters :
    0 < LC ∧ 0 < T0 ∧ (0:ℝ) < 23.4608 ∧
    23.4671 + 0.014 ≤ LC + 0.03901 ∧ 23.4639762 + 0.01 ≤ LC + 0.03901 := by
  simp only [LC, T0, ← Rat.cast_ofScientific (K := ℝ), ← Rat.cast_add (α := ℝ),
    Rat.cast_pos, Rat.cast_le]
  decide +kernel

theorem frozen_bound {l r R m : ℝ} {z : ℂ} {u : ℂ → ℂ}
    (hl : l ∈ J) (hz : z ∈ sphere (l : ℂ) r) (hr : l + r ≤ LC + R)
    (hu : ‖u z‖ ≤ m) : ‖frozenError u z‖ ≤ (1 + R / LC) * T0 * m := by
  obtain ⟨hc,hT,hp,_⟩ := parameters
  have h : ‖z‖ ≤ LC + R := by
    have hdist : ‖z - (l : ℂ)‖ = r := by rwa [← dist_eq_norm]
    apply (norm_le_norm_sub_add z (l : ℂ)).trans
    rw [hdist, Complex.norm_of_nonneg (hp.le.trans hl.1), add_comm]
    exact hr
  have hscale : ‖z‖ / LC ≤ 1 + R / LC := by
    rw [← div_self hc.ne', ← add_div]
    exact div_le_div_of_nonneg_right h hc.le
  rw [frozenError, norm_mul, norm_mul, norm_div, Complex.norm_of_nonneg hc.le,
    Complex.norm_of_nonneg hT.le]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hscale hT.le) hu (norm_nonneg _)
    (mul_nonneg ((div_nonneg (norm_nonneg _) hc.le).trans hscale) hT.le)

theorem frozen_diff {l : ℝ} {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (closedBall (l : ℂ) 0.014)) :
    DifferentiableOn ℂ (frozenError u) (closedBall (l : ℂ) 0.014) :=
  ((differentiableOn_id.div_const (LC : ℂ)).mul_const (T0 : ℂ)).mul hu

/-- Derive transversality from the two first variations of a common pencil. -/
theorem jet_speed {j : ℝ → ℂ → ℂ} {l : ℝ} {A c dj : ℂ}
    (hl : l ∈ J) (ha : 0.0000167 < ‖A‖)
    (hdisc : ∀ᶠ x in 𝓝 l, DifferentiableOn ℂ (j x) (closedBall 0 1) ∧
       ∀ z ∈ closedBall (0 : ℂ) 1, ‖j x z - A * z‖ < 0.068 * ‖A‖)
    (d : (ℝ × ℂ) →L[ℝ] ℂ)
    (hd : HasStrictFDerivAt (Function.uncurry j) d (l, selected (j l)))
    (he : ∀ x, d x = x.1 • (c+dj) + deriv (j l) (selected (j l)) * x.2)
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
  obtain ⟨ht,hz,hn,hloss,_⟩ := jet_root ha hj hj'
  have hsel := implicit_jet (j := j) (t := fun x => selected (j x)) hn
    (ht.trans (by norm_num)) hz (hdisc.mono fun _ h => (jet_root ha h.1 h.2).2.2.2.2) d hd he
  obtain ⟨hdiff,hmove⟩ := speed_split hn hsel (frozenError u) u hu hu' EventuallyEq.rfl
  refine ⟨hdiff, positive_speed hl (coarse_speed_error (frozenError u) (frozen_diff huD)
    ?_ (moving_speed hl ha hloss hb hmove)), hmove⟩
  exact fun z h => frozen_bound hl h ((add_le_add hl.2 le_rfl).trans parameters.2.2.2.1) (huB z (sphere_subset_closedBall h))

/-- The intermediate domain test `hc` come from
../karmanhopf/tools/tight.py, crossing, ../karmanhopf/runs/final-tight.log line 2. -/
theorem frozen_restrict {l : ℝ} {u : ℂ → ℂ} (hl : l ∈ J)
    (hloc : l < 23.4639762) (hu : ∀ z ∈ closedBall (l : ℂ) 0.014, ‖u z‖ ≤ 0.110)
    (hc : tightRatio 0.2761 0.110 ∈ Ioc 0 1)
    (hp : ∀ z ∈ sphere (l : ℂ) 0.01, ∀ D ∈ Ioc (0:ℝ) 1, ‖u z‖ ≤ D →
       ‖u z‖ ≤ tightRatio 0.2761 D) :
    ∀ z ∈ sphere (l : ℂ) 0.01, ‖frozenError u z‖ ≤
      (1 + 0.03901 / LC) * T0 * tightRatio 0.2761 (tightRatio 0.2761 0.110) := by
  intro z hz
  have h := hu z (closedBall_subset_closedBall (by norm_num) (sphere_subset_closedBall hz))
  exact frozen_bound hl hz ((add_le_add hloc.le le_rfl).trans parameters.2.2.2.2)
    (hp z hz _ hc (hp z hz 0.110 (by norm_num) h))

#print axioms frozen_bound
#print axioms frozen_diff
#print axioms jet_speed
#print axioms frozen_restrict
end Karman.Wake
