import Karman.Statement
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Physical kinetic energy in the spacetime Hilbert space -/

noncomputable section
namespace Karman.Wake
open MeasureTheory
open scoped Real

abbrev EnergySpace := Lp (EuclideanSpace ℝ (Fin 2)) 2 spacetime

/-- The oscillatory velocity with the Euclidean fiber norm, extended by zero
outside the domain of the spacetime L² representation. -/
def waveform (a : Oscillation) : EnergySpace := by
  classical
  let f : ℝ × Point → EuclideanSpace ℝ (Fin 2) := fun y => WithLp.toLp 2 (oscillatory a y)
  exact if h : MemLp f 2 spacetime then h.toLp f else 0

theorem waveform_ae {a : Oscillation} (ha : Y a) :
    ⇑(waveform a) =ᵐ[spacetime] fun y => WithLp.toLp 2 (oscillatory a y) := by
  have h : MemLp (fun y => WithLp.toLp 2 (oscillatory a y) : ℝ × Point → EuclideanSpace ℝ (Fin 2))
      2 spacetime := memLp_piLp_iff.mpr (memLp_pi_iff.mp ha.2.2.2.1)
  simp only [waveform, dif_pos h]
  exact h.coeFn_toLp

theorem physical_energy {a : Oscillation} (ha : Y a) :
    K a = ‖waveform a‖ ^ 2 / (4 * π) := by
  rw [K, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine congrArg (fun r : ℝ => r / (4 * π)) (integral_congr_ae ?_)
  filter_upwards [waveform_ae ha] with y hy
  simp only [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    hy, WithLp.ofLp_toLp, sq]

#print axioms waveform_ae
#print axioms physical_energy

end Karman.Wake
