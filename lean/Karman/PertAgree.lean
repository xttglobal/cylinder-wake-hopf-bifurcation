import Karman.Statement

/-! # Independence of the tested periodic equation from the chosen representatives -/

namespace Karman.Wake
open MeasureTheory

/-- At a fixed time, agreement of the mean and oscillatory jets and the time
derivative almost everywhere preserves the residual against every test field. -/
theorem pert_agree (a b : Oscillation) (t : ℝ) (u : Jet ℝ) (p : ℝ)
    (hm : ∀ᵐ x ∂dx, a.mean.u x = b.mean.u x ∧ (∀ i, a.mean.d i x = b.mean.d i x) ∧
      (∀ i j, a.mean.dd i j x = b.mean.dd i j x))
    (hw : ∀ᵐ x ∂dx, (a.W t).u x = (b.W t).u x ∧ (∀ i, (a.W t).d i x = (b.W t).d i x) ∧
      (∀ i j, (a.W t).dd i j x = (b.W t).dd i j x)) (hd : a.dt t =ᵐ[dx] b.dt t)
    (φ : Field ℝ) (ω : ℝ) :
    let F := fun c : Oscillation =>
      let z := perturb c t
      let r := fun y k => ω * c.dt t y k - lin p u z y k + p * conv z.u z y k
      ∫ y, (r y 0 * φ y 0 + r y 1 * φ y 1) ∂dx
    F a = F b := by
  dsimp only
  refine integral_congr_ae ?_
  filter_upwards [hm, hw, hd] with x hmx hwx hdx
  simp only [lin, lap, conv, perturb, Pi.add_apply, hmx.1, hmx.2.1, hmx.2.2,
    hwx.1, hwx.2.1, hwx.2.2, hdx]

#print axioms pert_agree

end Karman.Wake
