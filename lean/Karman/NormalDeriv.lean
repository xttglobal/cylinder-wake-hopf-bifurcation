import Karman.Augmented
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach

/-! The derivative of the normalized waveform equation in the waveform, length and frequency. -/

namespace Karman.Wake

/-- At the reference frequency the mixed waveform term vanishes. The two
scalar derivatives then complement the range of the waveform derivative. -/
theorem normal_deriv {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ℝ → X →L[ℝ] Y) (B : X →L[ℝ] Y) (v : X) (l w : ℝ)
    (π : Y →L[ℝ] ℂ) (m : ℂ) (hm : m.re ≠ 0) (ht : DifferentiableAt ℝ T l)
    (hπ : ∀ x, π (T l x) = 0)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (ι : Z →L[ℝ] X) (hinj : Function.Injective ((T l).comp ι))
    (hsur : ∀ y, π y = 0 → ∃ z, T l (ι z) = y)
    (ha : π (deriv T l v) = -m) (hb : π (B v) = Complex.I) :
    ∃ e : (Z × ℝ × ℝ) ≃L[ℝ] Y,
      HasFDerivAt (fun x : Z × ℝ × ℝ => T x.2.1 (v + ι x.1) + (x.2.2 - w) • B (v + ι x.1))
        e.toContinuousLinearMap (0,l,w) := by
  let C := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv T l v) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (B v)
  let J := ((T l).comp ι).coprod C
  have hJ : Function.Bijective J := by
    apply augmented_bijective ((T l).comp ι) π C m hm (fun z => hπ (ι z)) hinj hsur
    intro a b
    change π (a • deriv T l v + b • B v) = _
    rw [map_add, map_smul, map_smul, ha, hb, smul_neg]
  refine ⟨ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hJ.1)
    (LinearMap.range_eq_top.mpr hJ.2), ?_⟩
  let p : Z × ℝ × ℝ := (0,l,w)
  let P := ContinuousLinearMap.snd ℝ Z (ℝ × ℝ)
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp P
  let W := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp P
  let U := ι.comp (ContinuousLinearMap.fst ℝ Z (ℝ × ℝ))
  have du := (U.hasFDerivAt (x := p)).const_add v
  have dT := ht.hasDerivAt.hasFDerivAt.comp p L.hasFDerivAt
  have dw := (W.hasFDerivAt (x := p)).sub_const w
  apply ((dT.clm_apply du).add (dw.smul (B.hasFDerivAt.comp p du))).congr_fderiv
  apply ContinuousLinearMap.ext
  rintro ⟨z,a,b⟩
  change T l (ι z) + a • deriv T l (v + ι 0) + ((w - w) • B (ι z) + b • B (v + ι 0)) =
    T l (ι z) + (a • deriv T l v + b • B v)
  rw [map_zero, add_zero, sub_self, zero_smul, zero_add, add_assoc]

#print axioms normal_deriv

end Karman.Wake
