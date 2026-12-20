import Karman.PhysicalEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

namespace Karman.Wake
open MeasureTheory

/-- Replacing the steady mean by the zero jet preserves the oscillatory data. -/
theorem osc_mean_zero (q : ℝ) (a : Oscillation) (ha : Y a) :
    ∃ b : Oscillation, X₀ q b.mean ∧ Xnorm q b.mean = 0 ∧ b.mean.u = 0 ∧
      Y b ∧ waveform b = waveform a := by
  have hw (i : Idx) (S : Set Point) : Weak i (0 : Point → ℝ) 0 S := by
    refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_⟩
    intro φ _ _ _
    simp
  refine ⟨{a with mean := ⟨0, 0, 0⟩}, ?_, ?_, rfl, ha, rfl⟩
  · refine ⟨⟨⟨fun i _ => hw i Ω, fun i _ _ => hw i Ω⟩, ?_⟩, ?_, ?_⟩
    · simp [Xcoords]
    · exact Filter.Eventually.of_forall fun _ => zero_add _
    · intro i k
      simp only [Pi.zero_apply, sub_zero]
      exact hw i Set.univ
  · have hz (p : ENNReal) : lpNorm (fun _ : Point => (0 : ℝ)) p dx = 0 := lpNorm_zero p dx
    simp [Xnorm, Xcoords, hz]

#print axioms osc_mean_zero

end Karman.Wake
