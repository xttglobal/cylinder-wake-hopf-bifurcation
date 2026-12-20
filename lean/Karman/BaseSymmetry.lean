import Karman.Statement
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Reflection symmetry of the matched base flow and the corrected wake -/

namespace Karman.Wake
open MeasureTheory Filter
open scoped Topology

private theorem baseStream_reflect (l : ℝ) (x : Point) (hx : x.2 ≠ 0) :
    baseStream l (x.1, -x.2) = -baseStream l x := by
  simp only [baseStream, neg_sq, neg_lt_zero]
  split
  · exact neg_zero.symm
  · rcases hx.lt_or_gt with h | h
    · simp only [h, h.not_gt, if_true, if_false, neg_add, neg_neg]
    · simp only [h, h.not_gt, if_true, if_false, neg_add]

/-- Reflection preserves the longitudinal component and reverses the transverse one.
The derivative identity for a continuous linear equivalence also applies at points
where the totalized Fréchet derivative vanishes by nondifferentiability. -/
theorem base_symmetry (l : ℝ) (x : Point) (hx : x.2 ≠ 0) :
    baseFlow l (x.1, -x.2) 0 = baseFlow l x 0 ∧
    baseFlow l (x.1, -x.2) 1 = -baseFlow l x 1 := by
  let R : Point ≃L[ℝ] Point :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have ho : baseStream l ∘ R =ᶠ[𝓝 x] -baseStream l := by
    filter_upwards [continuousAt_snd.eventually_ne hx] with y hy
    exact baseStream_reflect l y hy
  have hd := ho.fderiv_eq (𝕜 := ℝ)
  rw [R.comp_right_fderiv, fderiv_neg] at hd
  have hd' (a b : ℝ) : fderiv ℝ (baseStream l) (x.1, -x.2) (a, -b) =
      -fderiv ℝ (baseStream l) x (a, b) :=
    DFunLike.congr_fun hd (a, b)
  have hv := hd' 0 1
  have hh := hd' 1 0
  have hy : ((0 : ℝ), -(1 : ℝ)) = -((0, 1) : Point) := Prod.ext neg_zero.symm rfl
  rw [hy, map_neg] at hv
  rw [neg_zero] at hh
  exact ⟨congrArg (fun a : ℝ => a - 1) (neg_inj.mp hv), congrArg Neg.neg hh⟩

/-- A symmetric wake-frame correction yields a symmetric velocity in the original frame. -/
theorem wake_symmetry (l : ℝ) (v : Jet ℝ)
    (h : ∀ᵐ x ∂dx, correction l v (-(x.1, -x.2)) 0 = correction l v (-x) 0 ∧
                    correction l v (-(x.1, -x.2)) 1 = -correction l v (-x) 1) : Symmetric v := by
  have hoff : ∀ᵐ x ∂dx, x.2 ≠ 0 :=
    ae_restrict_of_ae <| (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae
      ((volume : Measure ℝ).ae_ne 0)
  unfold Symmetric
  filter_upwards [h, hoff] with x hc hx
  obtain ⟨hc₀, hc₁⟩ := hc
  obtain ⟨hb₀, hb₁⟩ := base_symmetry l (-x) (neg_ne_zero.mpr hx)
  change baseFlow l (-(x.1, -x.2)) 0 = baseFlow l (-x) 0 at hb₀
  change baseFlow l (-(x.1, -x.2)) 1 = -baseFlow l (-x) 1 at hb₁
  simp only [correction, Pi.sub_apply, Pi.neg_apply, neg_neg, hb₀, hb₁,
    sub_eq_add_neg, neg_add] at hc₀ hc₁
  exact ⟨neg_inj.mp (add_right_cancel hc₀), neg_eq_iff_eq_neg.mp (add_right_cancel hc₁)⟩

#print axioms base_symmetry
#print axioms wake_symmetry

end Karman.Wake
