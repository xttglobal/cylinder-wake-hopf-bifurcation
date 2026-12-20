import Karman.Statement
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith

/-!
# The exterior of the unit disc

The complex norm gives the Euclidean radius even though the product type
`Point` carries the sup norm. A single defining function works along the wall.
-/

noncomputable section
namespace Karman.Wake

open Set Filter Metric
open scoped Topology

/-- The exterior of a bounded simply connected obstacle with a regular C² boundary. -/
def ExteriorDomain (D : Set Point) : Prop :=
  ∃ B : Set Point, B.Nonempty ∧ IsOpen B ∧ Bornology.IsBounded B ∧ IsSimplyConnected B ∧
    D = (closure B)ᶜ ∧ ∀ x ∈ frontier D, ∃ f : Point → ℝ, ContDiffAt ℝ 2 f x ∧
      f x = 0 ∧ fderiv ℝ f x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ D ↔ 0 < f y

private def wall (x : Point) : ℝ := x.1 ^ 2 + x.2 ^ 2 - 1

private lemma wall_regular (x : Point) (hx : wall x = 0) :
    fderiv ℝ wall x ≠ 0 := by
  -- Test the derivative in the radial direction.
  have hd := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2)).sub_const (1 : ℝ)
  intro h
  have hz : fderiv ℝ wall x x = 0 := by rw [h]; rfl
  change HasFDerivAt wall _ x at hd
  unfold wall at hx
  rw [hd.fderiv] at hz
  simp [nsmul_eq_mul] at hz
  linarith

theorem unit_exterior : ExteriorDomain Ω := by
  let e : Point ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  have he (x : Point) : ‖e x‖ = radius x := by
    rw [Complex.norm_def, Complex.normSq_apply, radius, pow_two, pow_two]
    rfl
  have hne : (ball (0 : ℂ) 1).Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  refine ⟨e ⁻¹' ball 0 1, hne.preimage e.surjective, isOpen_ball.preimage e.continuous,
    ?_, ?_, ?_, ?_⟩
  · have hc := e.isCompact_preimage.mpr (isCompact_closedBall (0 : ℂ) 1)
    exact hc.isBounded.subset (preimage_mono ball_subset_closedBall)
  · apply e.isSimplyConnected_preimage.mpr
    letI := (convex_ball (0 : ℂ) 1).contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible _
  · rw [← e.preimage_closure, closure_ball _ one_ne_zero]
    ext x
    rw [mem_compl_iff, mem_preimage, mem_closedBall_zero_iff, not_le, he]
    rfl
  · have hs : Ω = {y | 0 < wall y} := by
      ext y
      change 1 < Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ↔ 0 < y.1 ^ 2 + y.2 ^ 2 - 1
      rw [Real.lt_sqrt zero_le_one, one_pow, sub_pos]
    have hf : ContDiff ℝ 2 wall :=
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const
    intro x hx
    rw [hs] at hx
    have hx' : (0 : ℝ) = wall x := frontier_lt_subset_eq continuous_const hf.continuous hx
    refine ⟨wall, hf.contDiffAt, hx'.symm, wall_regular x hx'.symm, ?_⟩
    rw [hs]
    exact Eventually.of_forall fun _ => Iff.rfl

#print axioms unit_exterior

end Karman.Wake
