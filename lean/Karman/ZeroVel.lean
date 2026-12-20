import Karman.Statement
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

namespace Karman.Wake

open MeasureTheory

/-- The zero jet belongs to the velocity domain, with the zero test field
as an exact approximant for every tolerance. -/
theorem zero_vel : ∃ v : Jet ℂ, Z v ∧ v.u = 0 := by
  have hw (i : Idx) : Weak i (0 : Point → ℂ) 0 := by
    refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_⟩
    intro φ _ _ _
    simp
  have hp (i : Idx) : partialD i (0 : Field ℂ) = 0 := by
    funext x
    simp [partialD]
  have ht : Test (0 : Field ℂ) := by
    refine ⟨contDiff_zero_fun, .zero, by simp, ?_⟩
    intro x
    simp [hp]
  have hwall (i : Idx) (f g : Point → ℂ) (hf : f = 0) (hg : g = 0) : Weak i f g Set.univ := by
    subst hf; subst hg
    refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_⟩
    intro φ _ _ _
    simp
  refine ⟨⟨0, 0, 0⟩, ?_, rfl⟩
  refine ⟨⟨fun i _ => hw i, fun i _ _ => hw i⟩, MemLp.zero,
    fun _ => MemLp.zero, fun _ _ => MemLp.zero, ?_,
    fun i k => hwall i _ _ (by funext x; simp) (by funext x; simp)⟩
  intro ε hε
  refine ⟨0, ht, fun i => ?_⟩
  change lpNorm (0 - partialD i (0 : Field ℂ)) 2 dx < ε
  rwa [hp, sub_zero, lpNorm_zero]

#print axioms zero_vel

end Karman.Wake
