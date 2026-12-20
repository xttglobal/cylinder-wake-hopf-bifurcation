import Karman.NormalAnalytic
import Karman.NormalDeriv
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The local analytic branch of the normalized wake equation. -/

namespace Karman.Wake

open scoped Topology ContDiff

/-- Near zero amplitude, the normalized waveform, length and frequency are
uniquely determined by the amplitude and depend analytically on it. -/
theorem normal_ift {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ℝ → X →L[ℝ] Y) (B : X →L[ℝ] Y) (v : X) (l w : ℝ)
    (π : Y →L[ℝ] ℂ) (m : ℂ) (hm : m.re ≠ 0) (ht : AnalyticAt ℝ T l)
    (hπ : ∀ x, π (T l x) = 0)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (ι : Z →L[ℝ] X) (hinj : Function.Injective ((T l).comp ι))
    (hsur : ∀ y, π y = 0 → ∃ z, T l (ι z) = y)
    (ha : π (deriv T l v) = -m) (hb : π (B v) = Complex.I)
    (N : X →L[ℝ] X →L[ℝ] Y) (hv : T l v = 0) :
    let F := fun (x : ℝ) (z : Z × ℝ × ℝ) =>
      let p := v + ι z.1
      T z.2.1 p + (z.2.2 - w) • B p + (x * z.2.1) • N p p
    ∃ G : ℝ → Z × ℝ × ℝ, G 0 = (0,l,w) ∧ AnalyticAt ℝ G 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), F t (G t) = 0) ∧
      (∀ᶠ z in 𝓝 ((0 : ℝ), (0 : Z), l, w), F z.1 z.2 = 0 → z.2 = G z.1) := by
  intro F
  let R := Function.uncurry F
  have hR : ContDiffAt ℝ ω R (0, 0, l, w) :=
    (normal_analytic T B N v l w ι ht).contDiffAt
  have hzero : R (0, 0, l, w) = 0 := by simp [R, Function.uncurry, F, hv]
  obtain ⟨e, he⟩ := normal_deriv T B v l w π m hm ht.differentiableAt hπ Z ι hinj hsur ha hb
  have hslice : HasFDerivAt (F 0) e.toContinuousLinearMap (0,l,w) := by
    simpa only [F, zero_mul, zero_smul, add_zero] using he
  have hi : ((fderiv ℝ R (0, 0, l, w)).comp
      (ContinuousLinearMap.inr ℝ ℝ (Z × ℝ × ℝ))).IsInvertible := by
    refine ⟨e, hslice.unique ?_⟩
    exact (hR.differentiableAt (by simp)).hasFDerivAt.comp (0,l,w)
      (hasFDerivAt_prodMk_right (0 : ℝ) ((0 : Z),l,w))
  refine ⟨hR.implicitFunction (by simp) hi, hR.implicitFunction_apply_self (by simp) hi,
    (hR.contDiffAt_implicitFunction (by simp) hi).analyticAt, ?_, ?_⟩
  · exact (hR.eventually_apply_implicitFunction (by simp) hi).mono fun _ h => h.trans hzero
  · exact (hR.eventually_apply_eq_iff_implicitFunction (by simp) hi).mono fun _ h hz =>
      (h.mp (hz.trans hzero.symm)).symm

#print axioms normal_ift

end Karman.Wake
