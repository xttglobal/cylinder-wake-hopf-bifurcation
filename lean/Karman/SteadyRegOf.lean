import Karman.SteadyFieldOf
import Karman.WeakPartials

/-!
# `SteadyReg` without the partials clause

`correction_partials` (`WeakPartials.lean`) proves that the a.e. classical partials of a Lipschitz representative of
the correction equal `correctionGrad` on the annulus, from `Derivatives` of the velocity. `SteadyBranch` gives
`Derivatives` (Steady q l → X q → Derivatives). So the premise shrinks to `SteadyReg₂`: regularity of the
correction (measurable, bounded, a bounded Lipschitz representative vanishing on the wall) and the tight bound.
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open scoped Topology

/-- `SteadyReg` without the partials clause. -/
def SteadyReg₂ {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]
    (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow) : Prop :=
  ∀ l ∈ Ioo (23.4607 : ℝ) 23.4672,
    let g := correction l (wakeFlow o F raw outside l).vel
    Measurable g ∧ (∃ B : ℝ, ∀ x k, |g x k| ≤ B) ∧
    ∃ φ : Point → Idx → ℝ, Measurable φ ∧ (∃ B : ℝ, ∀ x k, |φ x k| ≤ B) ∧
      (∃ K : NNReal, LipschitzWith K φ) ∧ (∀ x, radius x = 1 → φ x = 0) ∧ φ =ᵐ[dx] g ∧
      (l ∈ Icc 23.463916 23.464021 → ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ JetData.tightG ^ 2)

/-- `SteadyReg` from the branch and `SteadyReg₂`. -/
theorem steadyReg_of {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]
    (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (hB : SteadyBranch (wakeFlow o F raw outside)) (hR : SteadyReg₂ o F raw outside) :
    SteadyReg o F raw outside := by
  intro l hl
  have hlI : l ∈ I := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  obtain ⟨hgm, hgB, φ, hφm, hφB, ⟨K, hK⟩, h1, hφg, ht⟩ := hR l hl
  have hD : Derivatives (wakeFlow o F raw outside l).vel :=
    ((hB l hlI).2.2 1.1 (by norm_num [admissible])).2.1.self_of_nhds.1.1
  exact ⟨hgm, hgB, φ, hφm, hφB, ⟨K, hK⟩, h1, hφg,
    correction_partials l _ hD φ hK hφg, ht⟩

#print axioms steadyReg_of

end Karman.Wake
