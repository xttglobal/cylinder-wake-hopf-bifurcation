import Karman.BaseStreamC1
import Karman.SeamLipschitz

/-! # ∇Ψ is Lipschitz on a disc, given the second-derivative bound off the seams

`notes/lean/basestream-c1-done.md`. Assembly of `baseStream_contDiff` (∇Ψ continuous) and
`Seam.lipschitzOn_disc_of_seams`. The pointwise hypothesis `hD2` (Ψ twice differentiable with ‖D²Ψ‖ ≤ L at the
points of the disc off finitely many circles about 0 and lines through 0) is not proved here: it is the chain-rule
half of step 2 of `notes/lean/rep-cartesian-plan.md`, from `matchedTame2`.
-/

noncomputable section
namespace Karman.Wake.BaseStream

/-- **∇Ψ is L-Lipschitz on the closed Euclidean disc of radius ρ**, given the knot data and the bound `hD2` on
‖D²Ψ‖ off the seams (circles of radii in R, lines through 0 at angles in A). -/
theorem baseGrad_lipschitzOn_disc (hR : Base.RadialKnotsData)
    (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (hW : Base.WallKnotData)
    (hX : Base.AxisKnotData) (l : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {L : NNReal} (R A : Finset ℝ)
    (hD2 : ∀ u ∈ Seam.disc ρ, Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R → (∀ b ∈ A, Seam.lineF b u ≠ 0) →
      DifferentiableAt ℝ (fderiv ℝ (baseStream l)) u ∧
        ‖fderiv ℝ (fderiv ℝ (baseStream l)) u‖ ≤ L) :
    LipschitzOnWith L (fderiv ℝ (baseStream l)) (Seam.disc ρ) :=
  Seam.lipschitzOn_disc_of_seams hρ
    ((baseStream_contDiff hR hA hW hX l).continuous_fderiv one_ne_zero) R A hD2

end Karman.Wake.BaseStream

#print axioms Karman.Wake.BaseStream.baseGrad_lipschitzOn_disc
