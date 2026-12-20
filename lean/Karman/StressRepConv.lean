import Karman.HQOrth
import Karman.BaseLocDone

/-!
# The stress clauses with `BaseLocOpen` and `HQOrth` discharged

`pencil_sub_stress_direct/adjoint` of `StressRepId` with `baseLocOpen` (`BaseLocDone`) and `hqOrth` (`HQOrth`):
the only hypothesis left is the BLOCKED `ConvRep A T₀ T₁` (convection representers).
-/

noncomputable section
namespace Karman.Wake.Stress
open JetData (monoC)
open scoped ComplexConjugate

theorem pencil_sub_stress_direct_conv (A : TrialData.TrialArchive) {T₀ T₁ : VK.E₁ →L[ℂ] VK.E₁}
    (hC : ConvRep A T₀ T₁) (W : VK.E₁ →L[ℂ] VK.E₁) (z t : ℂ) :
    (VK.pencilAt (trialV A) z W).op t ((VK.pencilAt (trialV A) z W).U t) -
        ∑ i ∈ Finset.range 13, monoC ((z - LC) / H0) t i • stressRep (VK.em κ₁) (rT A) 0 i =
      ∑ n : Fin 6, monoC ((z - LC) / H0) t n • (rK z • VK.gradOp κ₁ (trialV A 0 n) +
        (LC : ℂ) • (W - T₀ - ((z - LC) / H0) • T₁) (trialV A 0 n)) :=
  pencil_sub_stress_direct A baseLocOpen (hqOrth A) hC W z t

theorem pencil_sub_stress_adjoint_conv (A : TrialData.TrialArchive) {T₀ T₁ : VK.E₁ →L[ℂ] VK.E₁}
    (hC : ConvRep A T₀ T₁) (W : VK.E₁ →L[ℂ] VK.E₁) (z t : ℂ) :
    ContinuousLinearMap.adjoint ((VK.pencilAt (trialV A) z W).op t)
        ((VK.pencilAt (trialV A) z W).Z (star t)) -
        ∑ i ∈ Finset.range 13,
          monoC (star ((z - LC) / H0)) (star t) i • stressRep (VK.em κ₁) (rT A) 1 i =
      ∑ n : Fin 6, monoC (star ((z - LC) / H0)) (star t) n •
        (conj (rK z) • VK.gradOp κ₁ (trialV A 1 n) +
          (LC : ℂ) • (ContinuousLinearMap.adjoint W - ContinuousLinearMap.adjoint T₀ -
            star ((z - LC) / H0) • ContinuousLinearMap.adjoint T₁) (trialV A 1 n)) :=
  pencil_sub_stress_adjoint A baseLocOpen (hqOrth A) hC W z t

#print axioms pencil_sub_stress_direct_conv
#print axioms pencil_sub_stress_adjoint_conv

end Karman.Wake.Stress
