import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-! Local analytic corrections for moving trials, following Karman/SchurCorrect.lean. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- Subtract a unique analytic correction from a moving trial so that the
projected residual vanishes for all sufficiently small parameters. -/
theorem schur_trial {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L M : E →L[ℂ] E) (ι : F →L[ℂ] E) (Q : E →L[ℂ] G)
    (hb : Function.Bijective (Q.comp (L.comp ι)))
    (u : ℂ → E) (ha : AnalyticAt ℂ u 0) :
    ∃ x : ℂ → F, AnalyticAt ℂ x 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ),
      let f := fun y => Q ((L + t • M) (u t - ι y))
      f (x t) = 0 ∧ ∀ y, f y = 0 → y = x t := by
  let e := ContinuousLinearEquiv.ofBijective (Q.comp (L.comp ι))
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  let A := fun t : ℂ => 1 + t • e.symm.toContinuousLinearMap.comp (Q.comp (M.comp ι))
  let b := fun t : ℂ => e.symm (Q ((L + t • M) (u t)))
  have normalize (t : ℂ) (y : F) :
      Q ((L + t • M) (u t - ι y)) = 0 ↔ A t y = b t := by
    rw [map_sub, map_sub, sub_eq_zero, eq_comm, ← e.symm.injective.eq_iff]
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add Q, map_smul Q]
    change e.symm (e y + t • Q (M (ι y))) = b t ↔ y + t • e.symm (Q (M (ι y))) = b t
    rw [map_add, map_smul, e.symm_apply_apply]
  have hA : AnalyticAt ℂ A 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hP : AnalyticAt ℂ (fun t : ℂ => L + t • M) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hB : AnalyticAt ℂ b 0 := by
    have hu := ((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).analyticAt_bilinear _).comp₂ hP ha
    exact (e.symm.toContinuousLinearMap.analyticAt _).comp ((Q.analyticAt _).comp hu)
  have h₀ : IsUnit (A 0) := by simp [A]
  have hi : AnalyticAt ℂ (fun t => Ring.inverse (A t)) 0 :=
    (analyticOnNhd_inverse (𝕜 := ℂ) (A 0) h₀).comp hA
  refine ⟨fun t => Ring.inverse (A t) (b t), ?_, ?_⟩
  · exact ((ContinuousLinearMap.id ℂ (F →L[ℂ] F)).analyticAt_bilinear _).comp₂ hi hB
  · have hu : ∀ᶠ t in 𝓝 (0 : ℂ), IsUnit (A t) :=
      hA.continuousAt (Units.isOpen.mem_nhds h₀)
    filter_upwards [hu] with t ht
    refine ⟨(normalize t _).mpr ?_, fun y hy => ?_⟩
    · exact congrArg (fun f : F →L[ℂ] F => f (b t)) (Ring.mul_inverse_cancel _ ht)
    · rw [← (normalize t y).mp hy]
      exact congrArg (fun f : F →L[ℂ] F => f y) (Ring.inverse_mul_cancel _ ht).symm

#print axioms schur_trial

end Karman.Wake
