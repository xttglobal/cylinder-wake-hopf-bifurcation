import Karman.EnvRegion1
import Karman.FarGood

/-! # `FarEnvelope` from the spline envelope and the outer region

Region 1 (bx 111 ≤ log r < bx 167, the stored spline) is now a Lean consequence of the (b) premise
`EnvelopeStripCertified` (envelope.cpp) and the data premise `FluxWords` (`good_upper`, `good_lower`, `good_contDiff`,
`centreField_diff`). What remains of `FarEnvelope` is the outer region log r ≥ bx 167 (r ≥ 1.80·10⁵: the blend and
`Base.exterior`), stated as `FarOuterGood`: the good-point bounds of `farEnvelope_of_good` there.
-/

noncomputable section
namespace Karman.Wake
open EnvStrip EnvPolar

/-- **The outer region** (open; `notes/lean/envelope-plan.md`, "Regions 2 and 3"): at the points with log r ≥ bx 167
off finitely many circles about 0 and lines through 0, the base velocity is differentiable with ‖DU‖ ≤ 4.5·10⁻⁴
(sup norms) and |U|² ≤ 1.1. -/
def FarOuterGood : Prop :=
  ∃ R A : Finset ℝ, ∀ u : Point, 16998 ≤ radius u → Base.bx 167 ≤ Real.log (radius u) →
    Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R → (∀ b ∈ A, Seam.lineF b u ≠ 0) →
    DifferentiableAt ℝ (centreField LC) u ∧ ‖fderiv ℝ (centreField LC) u‖ ≤ 0.00045 ∧
    centreField LC u 0 ^ 2 + centreField LC u 1 ^ 2 ≤ 1.1

/-- **`FarEnvelope` from the spline envelope, the flux words and the outer region.** -/
theorem farEnvelope_of_strip (hS : EnvelopeStripCertified) (hW : Karman.BaseC.FluxWords) (hO : FarOuterGood) :
    FarEnvelope := by
  obtain ⟨R1, A1, hc⟩ := good_contDiff
  obtain ⟨R2, A2, hO⟩ := hO
  refine farEnvelope_of_good (R1 ∪ R2) (A1 ∪ A2) fun u hr hR hA => ?_
  have hR1 : Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R1 := fun h => hR (Finset.mem_union_left _ h)
  have hR2 : Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R2 := fun h => hR (Finset.mem_union_right _ h)
  have hA1 : ∀ b ∈ A1, Seam.lineF b u ≠ 0 := fun b hb => hA b (Finset.mem_union_left _ hb)
  have hA2 : ∀ b ∈ A2, Seam.lineF b u ≠ 0 := fun b hb => hA b (Finset.mem_union_right _ hb)
  by_cases hb : Real.log (radius u) < Base.bx 167
  · have hr1 : 1 < radius u := by linarith
    obtain ⟨hu2, hC⟩ := hc u hr1 hR1 hA1
    have hr16 : 16000 ≤ radius u := by linarith
    have h111 : Base.bx 111 ≤ Real.log (radius u) :=
      bx111_le_log.trans (Real.log_le_log (by norm_num) hr16)
    have hd := centreField_diff hu2 hr1 hb hC
    rcases lt_or_gt_of_ne hu2 with hneg | hpos
    · obtain ⟨a, b⟩ := good_lower hS hW bx167_le_bx174 hneg hr16 h111 hb hC
      exact ⟨hd, a, b⟩
    · obtain ⟨a, b⟩ := good_upper hS hW bx167_le_bx174 hpos hr16 h111 hb hC
      exact ⟨hd, a, b⟩
  · exact hO u hr (not_lt.1 hb) hR2 hA2

end Karman.Wake

#print axioms Karman.Wake.farEnvelope_of_strip
