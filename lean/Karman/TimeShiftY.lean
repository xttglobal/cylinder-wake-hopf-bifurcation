import Karman.OscShift

noncomputable section
namespace Karman.Wake
open MeasureTheory
open scoped ContDiff Real

/-- Change the time origin while keeping the mean fixed. -/
def timeShift (a : Oscillation) (θ : ℝ) : Oscillation :=
  ⟨a.mean, fun t => a.W (t + θ), fun t => a.dt (t + θ)⟩

/-- Time translation preserves the oscillation space given translation invariance
of spacetime square integrability and the periodic weak derivative identity. -/
theorem time_shift_y (a : Oscillation) (ha : Y a) (θ : ℝ)
    (hmem : ∀ (f : ℝ → Field ℝ) (_hp : Function.Periodic f (2 * π))
      (_hf : MemLp (joint f) 2 spacetime) (θ : ℝ),
      MemLp (joint fun t => f (t + θ)) 2 spacetime)
    (htest : ∀ (f g : ℝ → Idx → ℝ) (_hf : Function.Periodic f (2 * π))
      (_hg : Function.Periodic g (2 * π))
      (_h : (∫ t, f t ∂dτ) = 0 ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Function.Periodic φ (2 * π) →
        (∫ t, deriv φ t • f t ∂dτ) = -(∫ t, φ t • g t ∂dτ)) (θ : ℝ),
      (∫ t, f (t + θ) ∂dτ) = 0 ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Function.Periodic φ (2 * π) →
        (∫ t, deriv φ t • f (t + θ) ∂dτ) = -(∫ t, φ t • g (t + θ) ∂dτ)) :
    Y (timeShift a θ) := by
  obtain ⟨hW, hdt, hz, hu, ht, hd, hdd, hw⟩ := ha
  refine ⟨hW.add_const θ, hdt.add_const θ, ?_, ?_, hmem a.dt hdt ht θ, ?_, ?_, ?_⟩
  · refine osc_shift (fun t => Z (a.W t) ∧ H₂ (a.W t).u ∧ H₂ (a.dt t)) ?_ hz θ
    intro t
    simp only [hW t, hdt t]
  · exact hmem (fun t => (a.W t).u) (hW.comp Jet.u) hu θ
  · exact fun i => hmem (fun t => (a.W t).d i) (hW.comp fun v => v.d i) (hd i) θ
  · exact fun i j => hmem (fun t => (a.W t).dd i j) (hW.comp fun v => v.dd i j) (hdd i j) θ
  · filter_upwards [hw] with x hx
    exact htest (fun t => (a.W t).u x) (fun t => a.dt t x)
      (hW.comp fun v => v.u x) (hdt.comp fun u => u x) hx θ

#print axioms time_shift_y

end Karman.Wake
