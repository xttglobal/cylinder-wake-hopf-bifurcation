import Karman.PhysicalEnergy
import Mathlib.Tactic.Module

/-! # Rotation of a first harmonic in the spacetime energy space -/

namespace Karman.Wake
open MeasureTheory

/-- The original mode and its negative quarter-turn determine every phase shift. -/
theorem rot_mode {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] EnergySpace) (R : ℝ → X →L[ℝ] X) (v : X)
    (a c : Point → EuclideanSpace ℝ (Fin 2))
    (h : ⇑(M v) =ᵐ[spacetime] fun y => Real.cos y.1 • a y.2 - Real.sin y.1 • c y.2)
    (hr : ∀ t : ℝ, ⇑(M (R t v)) =ᵐ[spacetime] fun y =>
      Real.cos (y.1 + t) • a y.2 - Real.sin (y.1 + t) • c y.2) :
    ∀ t, M (R t v) = Real.cos t • M v - Real.sin t • M (-(R (Real.pi / 2) v)) := by
  intro t
  rw [map_neg, smul_neg, sub_neg_eq_add]
  apply Lp.ext
  filter_upwards [hr t, h, hr (Real.pi / 2),
    Lp.coeFn_add (Real.cos t • M v) (Real.sin t • M (R (Real.pi / 2) v)),
    Lp.coeFn_smul (Real.cos t) (M v), Lp.coeFn_smul (Real.sin t) (M (R (Real.pi / 2) v))]
    with y ht h₀ hπ hadd hcos hsin
  rw [ht, hadd, Pi.add_apply, hcos, hsin, Pi.smul_apply, Pi.smul_apply, h₀, hπ,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add, Real.sin_add]
  module

#print axioms rot_mode

end Karman.Wake
