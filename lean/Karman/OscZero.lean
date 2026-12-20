import Karman.PhysicalEnergy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

namespace Karman.Wake
open MeasureTheory

/-- The constant zero jet gives the zero element of the oscillatory space. -/
theorem osc_zero : ∃ a : Oscillation, Y a ∧ Ynorm a = 0 ∧ waveform a = 0 := by
  let v : Jet ℝ := ⟨0, 0, 0⟩
  let a : Oscillation := ⟨v, fun _ => v, 0⟩
  have hw (i : Idx) : Weak i (0 : Point → ℝ) 0 := by
    refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_⟩
    intro φ _ _ _
    simp
  have hp (i : Idx) : partialD i (0 : Field ℝ) = 0 := by
    funext x
    simp [partialD]
  have ht : Test (0 : Field ℝ) := by
    refine ⟨contDiff_zero_fun, .zero, by simp, ?_⟩
    intro x
    simp [hp]
  have h₂ : H₂ (0 : Field ℝ) := by
    refine ⟨MemLp.zero, fun ε hε => ⟨0, ht, ?_⟩⟩
    rwa [sub_zero, lpNorm_zero]
  have hwall (i : Idx) (f g : Point → ℝ) (hf : f = 0) (hg : g = 0) : Weak i f g Set.univ := by
    subst hf; subst hg
    refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_⟩
    intro φ _ _ _
    simp
  have hz : Z v := by
    refine ⟨⟨fun i _ => hw i, fun i _ _ => hw i⟩, MemLp.zero,
      fun _ => MemLp.zero, fun _ _ => MemLp.zero, fun ε hε => ⟨0, ht, fun i => ?_⟩,
      fun i k => hwall i _ _ (by funext x; simp [v]) (by funext x; simp [v])⟩
    change lpNorm (0 - partialD i (0 : Field ℝ)) 2 dx < ε
    rwa [hp, sub_zero, lpNorm_zero]
  have ha : Y a := by
    refine ⟨fun _ => rfl, fun _ => rfl, ae_of_all _ fun _ => ⟨hz, h₂, h₂⟩,
      MemLp.zero, MemLp.zero, fun _ => MemLp.zero, fun _ _ => MemLp.zero, ?_⟩
    exact ae_of_all _ fun x => by simp [a, v]
  refine ⟨a, ha, ?_, ?_⟩
  · have hn : lpNorm (joint fun _ => 0) 2 spacetime = 0 := lpNorm_zero 2 spacetime
    have hd : lpNorm (joint 0) 2 spacetime = 0 := lpNorm_zero 2 spacetime
    simp [Ynorm, oscillatory, a, v, hn, hd]
  · apply Lp.ext
    exact (waveform_ae ha).trans (Lp.coeFn_zero _ _ _).symm

#print axioms osc_zero

end Karman.Wake
