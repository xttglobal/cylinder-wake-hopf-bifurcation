import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Karman.Wake

/-- The negative half-turn acts continuously on the common kernel of the
two phase coordinates, expressed in the coordinates supplied by `ι`. -/
theorem phase_half {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace X] [CompleteSpace Z]
    (P Q : X →L[ℝ] ℝ) (ι : Z →L[ℝ] X) (hi : Function.Injective ι)
    (hc : ∀ z, P (ι z) = 0 ∧ Q (ι z) = 0)
    (hr : ∀ x, P x = 0 → Q x = 0 → ∃ z, ι z = x)
    (R : ℝ → X →L[ℝ] X)
    (hP : ∀ t x, P (R t x) = Real.cos t * P x + Real.sin t * Q x)
    (hQ : ∀ t x, Q (R t x) = Real.cos t * Q x - Real.sin t * P x) :
    ∃ A : Z →L[ℝ] Z, ∀ z, R Real.pi (ι z) = -(ι (A z)) := by
  let K := (P.prod Q).ker
  have mem : ∀ x, x ∈ K ↔ P x = 0 ∧ Q x = 0 := by
    intro x
    change (P x, Q x) = ((0 : ℝ), (0 : ℝ)) ↔ _
    simp only [Prod.mk.injEq]
  let j := ι.codRestrict K (fun z => (mem _).mpr (hc z))
  have hj : Function.Bijective j := by
    refine ⟨fun _ _ h => hi (congrArg K.subtypeL h), ?_⟩
    intro x
    obtain ⟨hp, hq⟩ := (mem _).mp x.property
    obtain ⟨z, hz⟩ := hr x hp hq
    exact ⟨z, Subtype.ext hz⟩
  let e := ContinuousLinearEquiv.ofBijective j (LinearMap.ker_eq_bot.mpr hj.1)
    (LinearMap.range_eq_top.mpr hj.2)
  let L := ((R Real.pi).comp ι).codRestrict K (by
    intro z
    apply (mem _).mpr
    simp only [ContinuousLinearMap.comp_apply, hP, hQ, (hc z).1, (hc z).2,
      mul_zero, zero_add, sub_zero, and_self])
  refine ⟨-(e.symm.toContinuousLinearMap.comp L), fun z => ?_⟩
  change R Real.pi (ι z) = -(ι (-(e.symm (L z))))
  rw [map_neg, neg_neg]
  exact congrArg K.subtypeL (e.apply_symm_apply (L z)).symm

#print axioms phase_half

end Karman.Wake
