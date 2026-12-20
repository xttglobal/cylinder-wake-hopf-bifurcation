import Karman.JetAgree
import Karman.TimeDtAgree
import Karman.WaveSlice
import Karman.DtSlice
import Karman.PertAgree
import Karman.ResWeak
import Karman.BinderType

namespace Karman.Wake
open MeasureTheory

/-- The linear, frequency and convection tests on the chosen representative
evaluate the equation on every representative of the same physical state. -/
theorem periodic_agree (q : ℝ) (a : Oscillation) (u : Jet ℝ) (p w : ℝ)
    (L B N : ℝ → Field ℝ → ℝ)
    (data : ∀ᵐ t ∂dτ, ∀ φ : Field ℝ, Test φ → binder_type% data in
      (res_weak a t u p w φ (L t φ) (B t φ) (N t φ)))
    (ha : X₀ q a.mean) (hya : Y a) (b : Oscillation) (hb : X₀ q b.mean) (hyb : Y b)
    (hw : waveform a = waveform b) (hm : a.mean.u =ᵐ[dx] b.mean.u) :
    ∀ᵐ t ∂dτ, ∀ φ : Field ℝ, Test φ → ∀ ω : ℝ,
      let z := perturb b t
      let r := fun y k => ω * b.dt t y k - lin p u z y k + p * conv z.u z y k
      (∫ y, (r y 0 * φ y 0 + r y 1 * φ y 1) ∂dx) =
        L t φ + (ω - w) * B t φ + p * N t φ := by
  obtain ⟨hs,ht⟩ := wave_slice a b hya hyb hw
  have hd := dt_slice a b hya hyb ht time_dt_agree
  have hmean := jet_agree _ _ ha.1.1 hb.1.1 hm
  filter_upwards [hs,hd,hya.2.2.1,hyb.2.2.1,data] with t hv hdt ha' hb' h φ hφ ω
  have hjet := jet_agree _ _ ha'.1.1 hb'.1.1 hv
  exact (pert_agree a b t u p hmean hjet hdt φ ω).symm.trans
    (res_weak a t u p w φ _ _ _ (h φ hφ) ω)

#print axioms periodic_agree
end Karman.Wake
