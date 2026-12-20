import Karman.JetAgree
import Karman.TimeDtAgree
import Karman.WaveEqShift
import Karman.WaveSlice
import Karman.DtSlice

namespace Karman.Wake
open MeasureTheory

/-- For square-integrable fields, equality on almost every spatial slice
suffices for equality of the spacetime norms. -/
private theorem joint_lpNorm_agree {f g : ℝ → Field ℝ}
    (hf : MemLp (joint f) 2 spacetime) (hg : MemLp (joint g) 2 spacetime)
    (he : ∀ᵐ t ∂dτ, f t =ᵐ[dx] g t) :
    lpNorm (joint f) 2 spacetime = lpNorm (joint g) 2 spacetime := by
  letI : SFinite dx := by unfold dx; infer_instance
  have hm : NullMeasurableSet {y | joint f y = joint g y} (dτ.prod dx) :=
    hf.1.nullMeasurableSet_eq_fun hg.1
  obtain ⟨s, hs, hsm, hse⟩ := hm.exists_measurable_subset_ae_eq
  have hfull : ∀ᵐ y ∂dτ.prod dx, y ∈ s := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hsm).mpr ?_
    filter_upwards [he, Measure.ae_ae_of_ae_prod hse] with t ht ht'
    filter_upwards [ht, ht'] with x hx hx' using hx'.mpr hx
  have h : joint f =ᵐ[spacetime] joint g := hfull.mono fun _ hy => hs hy
  simp only [lpNorm, if_pos hf.1, if_pos hg.1, eLpNorm_congr_ae h]

/-- The oscillatory velocity determines the norm including all weak derivatives. -/
theorem ynorm_agree (a b : Oscillation) (ha : Y a) (hb : Y b)
    (hu : oscillatory a =ᵐ[spacetime] oscillatory b) : Ynorm a = Ynorm b := by
  obtain ⟨hs, ht⟩ := wave_slice a b ha hb (wave_eq_shift a b ha hb hu)
  have hd := dt_slice a b ha hb ht time_dt_agree
  have hj : ∀ᵐ t ∂dτ, ∀ᵐ x ∂dx,
      (∀ i, (a.W t).d i x = (b.W t).d i x) ∧
      (∀ i j, (a.W t).dd i j x = (b.W t).dd i j x) := by
    filter_upwards [hs, ha.2.2.1, hb.2.2.1] with t hv ha' hb'
    exact (jet_agree _ _ ha'.1.1 hb'.1.1 hv).mono fun _ hx => hx.2
  unfold Ynorm
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl ?_)
  · exact joint_lpNorm_agree (f := fun t => (a.W t).u) (g := fun t => (b.W t).u)
      ha.2.2.2.1 hb.2.2.2.1 hs
  · exact joint_lpNorm_agree ha.2.2.2.2.1 hb.2.2.2.2.1 hd
  intro i _
  refine congrArg₂ (· + ·) (joint_lpNorm_agree (ha.2.2.2.2.2.1 i) (hb.2.2.2.2.2.1 i) ?_)
    (Finset.sum_congr rfl ?_)
  · exact hj.mono fun _ h => h.mono fun _ hx => hx.1 i
  intro j _
  refine joint_lpNorm_agree (ha.2.2.2.2.2.2.1 i j) (hb.2.2.2.2.2.2.1 i j) ?_
  exact hj.mono fun _ h => h.mono fun _ hx => hx.2 i j

#print axioms ynorm_agree

end Karman.Wake
