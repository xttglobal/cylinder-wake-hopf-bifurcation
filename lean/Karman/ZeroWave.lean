import Karman.FourierUnique
import Karman.PhysicalEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-! # Uniqueness of a mean-free waveform from its positive time modes -/

namespace Karman.Wake
open MeasureTheory
open scoped Real

/-- The unnormalized time coefficient of the oscillatory velocity. -/
noncomputable def timeMode (k : ℕ) (a : Oscillation) (x : Point) (i : Idx) : ℂ :=
  ∫ t, Complex.exp (-(k:ℂ)*(t:ℂ)*Complex.I) * ((a.W t).u x i : ℂ) ∂dτ

/-- An oscillation in `Y` has zero waveform if all its positive time modes vanish. -/
theorem zero_wave (a : Oscillation) (h : Y a)
    (hz : ∀ k : ℕ, 1 ≤ k → timeMode k a =ᵐ[dx] 0) :
    waveform a = 0 := by
  letI : IsFiniteMeasure dτ := by unfold dτ; infer_instance
  letI : SFinite dx := by unfold dx; infer_instance
  have hi (i : Idx) : MemLp (fun y => oscillatory a y i) 2 (dτ.prod dx) :=
    memLp_pi_iff.mp h.2.2.2.1 i
  have slices : ∀ᵐ x ∂dx, ∀ i, MemLp (fun t => (a.W t).u x i) 2 dτ := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(hi i).1.prodMk_right, (hi i).integrable_sq.prod_left_ae] with x hm hs
    exact (memLp_two_iff_integrable_sq hm).mpr hs
  have modes : ∀ᵐ x ∂dx, ∀ k : ℕ, 1 ≤ k → timeMode k a x = 0 := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hk : 1 ≤ k
    · filter_upwards [hz k hk] with x hx using fun _ => hx
    · exact ae_of_all _ fun _ hk' => (hk hk').elim
  -- Integrate the squared velocity in time first, so each slice may have its own null set.
  have hsq : Integrable (fun y => sq (oscillatory a y)) (dτ.prod dx) :=
    (hi 0).integrable_sq.add (hi 1).integrable_sq
  have he : K a = 0 := by
    rw [K, spacetime, integral_prod_symm _ hsq, div_eq_zero_iff]
    left
    refine integral_eq_zero_of_ae ?_
    filter_upwards [slices, modes, h.2.2.2.2.2.2.2] with x hx hk hm
    have ht (i : Idx) : (fun t => (a.W t).u x i) =ᵐ[dτ] 0 := by
      refine zero_modes _ (hx i) ?_ (fun k hpos => congrFun (hk k hpos) i)
      exact (eval_integral (f := fun t => (a.W t).u x)
        (fun j => (hx j).integrable (by norm_num)) i).symm.trans (congrFun hm.1 i)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ht 0, ht 1] with t h₀ h₁
    change (a.W t).u x 0 = 0 at h₀
    change (a.W t).u x 1 = 0 at h₁
    change (a.W t).u x 0 ^ 2 + (a.W t).u x 1 ^ 2 = 0
    simp [h₀, h₁]
  rw [physical_energy h] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp he).resolve_right (by positivity)))

#print axioms zero_wave
end Karman.Wake
