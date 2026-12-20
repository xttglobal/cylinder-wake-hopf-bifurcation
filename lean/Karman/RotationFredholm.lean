import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! Fredholm reduction for a rotated operator with a finite-dimensional correction.
The spectral argument follows
`../quintic/inputs/openai-math/lean/OAI/Analysis/LiebThirring/CompactAlternative.lean`.
-/

namespace Karman.Wake

open scoped InnerProduct

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]

/-- Invertibility after rotation and a finite-rank correction gives the
Fredholm alternative for every compact perturbation of the original operator. -/
theorem rotation_fredholm (L : E →L[ℂ] E) (Λ : E →L[ℂ] F) {d : ℂ}
    (hd : d ≠ 0) (hi : Function.Bijective (d • L + Λ† ∘L Λ : E →L[ℂ] E)) :
    ∀ K : E →L[ℂ] E, IsCompactOperator K → Function.Injective (L + K) →
      Function.Surjective (L + K) := by
  intro K hK hinj
  let e := ContinuousLinearEquiv.ofBijective (d • L + Λ† ∘L Λ)
    (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2)
  let C := Λ† ∘L Λ - d • K
  let T := e.symm.toContinuousLinearMap.comp C
  haveI : ProperSpace F := FiniteDimensional.proper ℂ F
  have hC : IsCompactOperator C :=
    ((isCompactOperator_of_locallyCompactSpace_dom Λ).clm_comp (Λ†)).sub (hK.smul d)
  have hT : IsCompactOperator T := hC.clm_comp e.symm.toContinuousLinearMap
  have factor (x : E) : d • (L + K) x = e ((1 - T : E →L[ℂ] E) x) := by
    change d • (L x + K x) = e (x - e.symm (C x))
    rw [map_sub, e.apply_symm_apply]
    change d • (L x + K x) = d • L x + (Λ†) (Λ x) - ((Λ†) (Λ x) - d • K x)
    rw [smul_add, add_sub_assoc, sub_sub_cancel]
  rcases hT.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℂ) ≠ 0) with he | hr
  · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have hfix := hx.apply_eq_smul
    change T x = (1 : ℂ) • x at hfix
    rw [one_smul] at hfix
    have hz : (L + K) x = 0 := by
      apply (smul_eq_zero_iff_right hd).mp
      rw [factor]
      change e (x - T x) = 0
      rw [hfix, sub_self, map_zero]
    exact (hx.2 (hinj (hz.trans (map_zero (L + K)).symm))).elim
  · rw [spectrum.mem_resolventSet_iff, map_one, ContinuousLinearMap.isUnit_iff_bijective] at hr
    intro y
    obtain ⟨x, hx⟩ := hr.2 (e.symm (d • y))
    refine ⟨x, (smul_right_inj hd).mp ?_⟩
    rw [factor, hx, e.apply_symm_apply]

#print axioms rotation_fredholm

end Karman.Wake
