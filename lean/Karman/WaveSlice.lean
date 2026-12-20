import Karman.PhysicalEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-! # Equality of velocity slices for representatives of the same waveform -/

namespace Karman.Wake
open MeasureTheory

/-- Equal waveforms agree on almost every slice in either direction. On the
time slices, both weak time derivatives also have square-integrable components. -/
theorem wave_slice (a b : Oscillation) (ha : Y a) (hb : Y b) (he : waveform a = waveform b) :
    (∀ᵐ t ∂dτ, (a.W t).u =ᵐ[dx] (b.W t).u) ∧
    ∀ᵐ x ∂dx, (fun t => (a.W t).u x) =ᵐ[dτ] (fun t => (b.W t).u x) ∧
      (∀ i, MemLp (fun t => a.dt t x i) 2 dτ) ∧ (∀ i, MemLp (fun t => b.dt t x i) 2 dτ) := by
  letI : IsFiniteMeasure dτ := by unfold dτ; infer_instance
  letI : SFinite dx := by unfold dx; infer_instance
  have h : ∀ᵐ y ∂dτ.prod dx, oscillatory a y = oscillatory b y := by
    have hw := waveform_ae ha
    rw [he] at hw
    filter_upwards [hw, waveform_ae hb] with y hya hyb
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => WithLp.ofLp v) (hya.symm.trans hyb)
  refine ⟨Measure.ae_ae_of_ae_prod h, ?_⟩
  have slices (v : Oscillation) (hv : Y v) :
      ∀ᵐ x ∂dx, ∀ i, MemLp (fun t => v.dt t x i) 2 dτ := by
    refine ae_all_iff.mpr fun i => ?_
    have hi : MemLp (fun y => joint v.dt y i) 2 (dτ.prod dx) :=
      memLp_pi_iff.mp hv.2.2.2.2.1 i
    filter_upwards [hi.1.prodMk_right, hi.integrable_sq.prod_left_ae] with x hm hs
    exact (memLp_two_iff_integrable_sq hm).mpr hs
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h), slices a ha, slices b hb]
    with x hx hax hbx using ⟨hx, hax, hbx⟩

#print axioms wave_slice

end Karman.Wake
