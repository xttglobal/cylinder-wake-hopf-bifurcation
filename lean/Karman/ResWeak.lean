import Karman.Statement
import Mathlib.Tactic.Ring

namespace Karman.Wake
open MeasureTheory

/-- Test the periodic residual at frequency `ω` using its linear part at `w`. -/
theorem res_weak (a : Oscillation) (t : ℝ) (u : Jet ℝ) (p w : ℝ) (φ : Field ℝ)
    (L B N : ℝ)
    (data : let z := perturb a t
            let f := fun y k => w * a.dt t y k - lin p u z y k
            let g := fun y k => a.dt t y k
            let h := fun y k => conv z.u z y k
            let dot := fun v : Field ℝ => fun y => v y 0 * φ y 0 + v y 1 * φ y 1
            Integrable (dot f) dx ∧ Integrable (dot g) dx ∧ Integrable (dot h) dx ∧
            (∫ y, dot f y ∂dx) = L ∧ (∫ y, dot g y ∂dx) = B ∧ (∫ y, dot h y ∂dx) = N)
    (ω : ℝ) :
    let z := perturb a t
    let r := fun y k => ω * a.dt t y k - lin p u z y k + p * conv z.u z y k
    (∫ y, (r y 0 * φ y 0 + r y 1 * φ y 1) ∂dx) = L + (ω - w) * B + p * N := by
  dsimp only at data ⊢
  obtain ⟨hf, hg, hh, hL, hB, hN⟩ := data
  have hω := hg.const_mul (ω - w)
  rw [← hL, ← hB, ← hN, ← integral_const_mul (ω - w), ← integral_const_mul p,
    ← integral_add hf hω, ← integral_add (hf.fun_add hω) (hh.const_mul p)]
  apply integral_congr_ae
  filter_upwards with y
  ring

#print axioms res_weak

end Karman.Wake
