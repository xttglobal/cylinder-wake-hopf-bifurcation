import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.MetricSpace.Contracting

namespace Karman.Wake

open Metric

/-- A small holomorphic perturbation of the identity has exactly one zero in
the unit disc, and that zero is simple. -/
theorem small_root (e : ℂ → ℂ) (hd : DifferentiableOn ℂ e (closedBall 0 1))
    (he : ∀ z ∈ closedBall (0 : ℂ) 1, ‖e z‖ < 0.110) :
    (∃! z, z ∈ closedBall (0 : ℂ) 1 ∧ e z = z) ∧
    ∀ z ∈ closedBall (0 : ℂ) 1, e z = z → deriv e z ≠ 1 := by
  let D := closedBall (0 : ℂ) 0.25
  have hsub : D ⊆ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall (by norm_num)
  have himage : Set.MapsTo e (closedBall 0 1) D := by
    intro z hz
    change dist (e z) 0 ≤ 0.25
    rw [dist_zero_right]
    exact (he z hz).le.trans (by norm_num)
  have hsmall (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hfix : e z = z) : z ∈ D :=
    hfix ▸ himage hz
  -- Cauchy's estimate applies on a disc of radius 1/2 around every point of D.
  have hbound (z : ℂ) (hz : z ∈ D) : ‖deriv e z‖ ≤ 0.22 := by
    have hdisc : closedBall z 0.5 ⊆ closedBall (0 : ℂ) 1 := by
      apply closedBall_subset_closedBall'
      exact (add_le_add_right (show dist z 0 ≤ 0.25 from hz) 0.5).trans (by norm_num)
    calc
      ‖deriv e z‖ ≤ 0.110 / 0.5 :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
          (hd.diffContOnCl_ball hdisc) fun w hw => (he w (hdisc (sphere_subset_closedBall hw))).le
      _ ≤ 0.22 := by norm_num
  constructor
  · have hdiff (z : ℂ) (hz : z ∈ D) : DifferentiableAt ℂ e z :=
      hd.differentiableAt (closedBall_mem_nhds_of_mem
        (closedBall_subset_ball (by norm_num : (0.25 : ℝ) < 1) hz))
    have hmap : Set.MapsTo e D D := fun _ hz => himage (hsub hz)
    let G := hmap.restrict e D D
    have hc : ContractingWith ⟨0.22, by norm_num⟩ G := by
      refine ⟨show (0.22 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
      intro x y
      change dist (e x) (e y) ≤ 0.22 * dist (x : ℂ) (y : ℂ)
      rw [dist_eq_norm, dist_eq_norm]
      exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound
        (convex_closedBall _ _) y.property x.property
    letI : CompleteSpace D := isClosed_closedBall.isComplete.completeSpace_coe
    letI : Nonempty D := ⟨⟨0, mem_closedBall_self (by norm_num)⟩⟩
    let z := ContractingWith.fixedPoint G hc
    refine ⟨z, ⟨hsub z.property, congrArg Subtype.val hc.fixedPoint_isFixedPt⟩, ?_⟩
    rintro w ⟨hw, hfix⟩
    let y : D := ⟨w, hsmall w hw hfix⟩
    have hy : G y = y := Subtype.ext hfix
    exact congrArg Subtype.val (hc.fixedPoint_unique hy)
  · intro z hz hfix hone
    have h := hbound z (hsmall z hz hfix)
    rw [hone, norm_one] at h
    norm_num at h

#print axioms small_root

end Karman.Wake
