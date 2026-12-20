import Karman.ConvPtCalc
import Karman.StreamNorm

/-! # The flat derivatives of a log-polar stream through its planar stream

For a `StreamHyp` stream `Ψ` with planar stream `ls = liftStream Ψ c₀` (`ls(e^w) = Ψ(w)`), at a point
`p = ef s t = e^{s + it}` where `D ls` is differentiable (`trial_jets`):

  `dξ Ψ (s + it) = D ls(p) p`,  `dθ Ψ (s + it) = D ls(p) (rot p)`,
  `lapLP Ψ (s + it) = D² ls(p) p p + D² ls(p) (rot p) (rot p)`.

`ae_diff_fderiv_lift`: `D ls` is differentiable almost everywhere (Rademacher; `D ls` is Lipschitz).
-/

noncomputable section
namespace Karman.Wake
namespace ConvPt
open Set Filter Topology MeasureTheory

/-- `w ↦ e^w` as a point of the plane. -/
def expPt (w : ℂ) : Point := toC.symm (Complex.exp w)

lemma toC_ef (w : ℂ) : toC (ef w.re w.im) = Complex.exp w := by
  apply Complex.ext
  · simp [toC, ef, Complex.exp_re]
  · simp [toC, ef, Complex.exp_im]

lemma expPt_eq (w : ℂ) : expPt w = ef w.re w.im := by
  rw [expPt, ← toC_ef]
  exact toC.symm_apply_apply _

lemma contDiff_expPt : ContDiff ℝ 2 expPt :=
  (toC.symm : ℂ →L[ℝ] Point).contDiff.comp Complex.contDiff_exp

lemma differentiable_fderiv_expPt : Differentiable ℝ (fderiv ℝ expPt) :=
  (contDiff_expPt.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

lemma hasDerivAt_ptC_fst (s t : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) + (t : ℂ) * Complex.I) 1 s := by
  simpa using ((hasDerivAt_id s).ofReal_comp).add_const ((t : ℂ) * Complex.I)

lemma hasDerivAt_ptC_snd (s t : ℝ) :
    HasDerivAt (fun t : ℝ => (s : ℂ) + (t : ℂ) * Complex.I) Complex.I t := by
  simpa using (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).const_add (s : ℂ)

lemma ef_ptC (s t : ℝ) : ef ((s : ℂ) + (t : ℂ) * Complex.I).re ((s : ℂ) + (t : ℂ) * Complex.I).im =
    ef s t := by
  simp

section Trial
variable {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
include h

lemma psi_eq (w : ℂ) : Ψ w = liftStream Ψ c₀ (expPt w) := by
  have hz : toC (expPt w) = Complex.exp w := toC.apply_symm_apply _
  exact (h.liftStream_eq_of_exp (by rw [hz]; exact Complex.exp_ne_zero w) hz.symm).symm

lemma psi_ptC (s t : ℝ) : Ψ ((s : ℂ) + (t : ℂ) * Complex.I) = liftStream Ψ c₀ (ef s t) := by
  rw [psi_eq h, expPt_eq, ef_ptC]

lemma dxi_all (s t : ℝ) :
    fderiv ℝ Ψ ((s : ℂ) + (t : ℂ) * Complex.I) 1 =
      fderiv ℝ (liftStream Ψ c₀) (ef s t) (ef s t) := by
  have h1 : HasDerivAt (fun s : ℝ => Ψ ((s : ℂ) + (t : ℂ) * Complex.I))
      (fderiv ℝ Ψ ((s : ℂ) + (t : ℂ) * Complex.I) 1) s :=
    (h.diff _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_ptC_fst s t)
  have e : (fun s : ℝ => Ψ ((s : ℂ) + (t : ℂ) * Complex.I)) = fun s => liftStream Ψ c₀ (ef s t) :=
    funext fun s => psi_ptC h s t
  rw [e] at h1
  exact h1.unique (hasDerivAt_line_fst (h.differentiable_liftStream _))

lemma dth_all (s t : ℝ) :
    fderiv ℝ Ψ ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I =
      fderiv ℝ (liftStream Ψ c₀) (ef s t) (rotL (ef s t)) := by
  have h1 : HasDerivAt (fun t : ℝ => Ψ ((s : ℂ) + (t : ℂ) * Complex.I))
      (fderiv ℝ Ψ ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I) t :=
    (h.diff _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ptC_snd s t)
  have e : (fun t : ℝ => Ψ ((s : ℂ) + (t : ℂ) * Complex.I)) = fun t => liftStream Ψ c₀ (ef s (1 * t)) :=
    funext fun t => by rw [one_mul]; exact psi_ptC h s t
  rw [e] at h1
  have h2 := hasDerivAt_line_snd (F := liftStream Ψ c₀) (s := s) (t := t) (σ := 1)
    (h.differentiable_liftStream _)
  rw [h1.unique h2, one_mul, one_smul]

lemma fderiv_psi_eq (w : ℂ) :
    fderiv ℝ Ψ w = (fderiv ℝ (liftStream Ψ c₀) (expPt w)).comp (fderiv ℝ expPt w) := by
  have e : (liftStream Ψ c₀ ∘ expPt) = Ψ := (funext (psi_eq h)).symm
  calc fderiv ℝ Ψ w = fderiv ℝ (liftStream Ψ c₀ ∘ expPt) w := by rw [e]
    _ = _ := fderiv_comp w (h.differentiable_liftStream _)
        (contDiff_expPt.differentiable (by norm_num) w)

lemma differentiableAt_fderiv_psi {w : ℂ}
    (hd : DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) (expPt w)) :
    DifferentiableAt ℝ (fderiv ℝ Ψ) w := by
  have e : fderiv ℝ Ψ = fun w => (fderiv ℝ (liftStream Ψ c₀) (expPt w)).comp (fderiv ℝ expPt w) :=
    funext (fderiv_psi_eq h)
  rw [e]
  have h1 : DifferentiableAt ℝ (fun w => fderiv ℝ (liftStream Ψ c₀) (expPt w)) w :=
    hd.comp w (contDiff_expPt.differentiable (by norm_num) w)
  exact h1.clm_comp (differentiable_fderiv_expPt w)

/-- **The flat derivatives of the stream at `s + it` through the planar stream at `ef s t`.** -/
theorem trial_jets {s0 t0 : ℝ} (hd : DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) (ef s0 t0)) :
    dξ Ψ ((s0 : ℂ) + (t0 : ℂ) * Complex.I) = fderiv ℝ (liftStream Ψ c₀) (ef s0 t0) (ef s0 t0) ∧
    dθ Ψ ((s0 : ℂ) + (t0 : ℂ) * Complex.I) =
      fderiv ℝ (liftStream Ψ c₀) (ef s0 t0) (rotL (ef s0 t0)) ∧
    lapLP Ψ ((s0 : ℂ) + (t0 : ℂ) * Complex.I) =
      fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) (ef s0 t0) (ef s0 t0) (ef s0 t0) +
        fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) (ef s0 t0) (rotL (ef s0 t0)) (rotL (ef s0 t0)) := by
  refine ⟨dxi_all h s0 t0, dth_all h s0 t0, ?_⟩
  have hw : expPt ((s0 : ℂ) + (t0 : ℂ) * Complex.I) = ef s0 t0 := by rw [expPt_eq, ef_ptC]
  have hD : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) ((s0 : ℂ) + (t0 : ℂ) * Complex.I)) ((s0 : ℂ) + (t0 : ℂ) * Complex.I) :=
    (differentiableAt_fderiv_psi h (by rw [hw]; exact hd)).hasFDerivAt
  have a1 : HasDerivAt (fun s : ℝ => fderiv ℝ Ψ ((s : ℂ) + (t0 : ℂ) * Complex.I) 1)
      (fderiv ℝ (fderiv ℝ Ψ) ((s0 : ℂ) + (t0 : ℂ) * Complex.I) 1 1) s0 := by
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ Ψ ((s : ℂ) + (t0 : ℂ) * Complex.I))
        (fderiv ℝ (fderiv ℝ Ψ) ((s0 : ℂ) + (t0 : ℂ) * Complex.I) 1) s0 :=
      hD.comp_hasDerivAt s0 (hasDerivAt_ptC_fst s0 t0)
    exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp_hasDerivAt s0 h2
  have a2 : HasDerivAt (fun s : ℝ => fderiv ℝ Ψ ((s : ℂ) + (t0 : ℂ) * Complex.I) 1)
      (fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) (ef s0 t0) (ef s0 t0) (ef s0 t0) +
        fderiv ℝ (liftStream Ψ c₀) (ef s0 t0) (ef s0 t0)) s0 := by
    have e : (fun s : ℝ => fderiv ℝ Ψ ((s : ℂ) + (t0 : ℂ) * Complex.I) 1) =
        fun s => fderiv ℝ (liftStream Ψ c₀) (ef s t0) (ef s t0) :=
      funext fun s => dxi_all h s t0
    rw [e]
    exact hasDerivAt_dline_fst hd
  have b1 : HasDerivAt (fun t : ℝ => fderiv ℝ Ψ ((s0 : ℂ) + (t : ℂ) * Complex.I) Complex.I)
      (fderiv ℝ (fderiv ℝ Ψ) ((s0 : ℂ) + (t0 : ℂ) * Complex.I) Complex.I Complex.I) t0 := by
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ Ψ ((s0 : ℂ) + (t : ℂ) * Complex.I))
        (fderiv ℝ (fderiv ℝ Ψ) ((s0 : ℂ) + (t0 : ℂ) * Complex.I) Complex.I) t0 :=
      hD.comp_hasDerivAt t0 (hasDerivAt_ptC_snd s0 t0)
    exact (ContinuousLinearMap.apply ℝ ℂ Complex.I).hasFDerivAt.comp_hasDerivAt t0 h2
  have b2 : HasDerivAt (fun t : ℝ => fderiv ℝ Ψ ((s0 : ℂ) + (t : ℂ) * Complex.I) Complex.I)
      (fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) (ef s0 t0) (rotL (ef s0 t0)) (rotL (ef s0 t0)) -
        fderiv ℝ (liftStream Ψ c₀) (ef s0 t0) (ef s0 t0)) t0 := by
    have e : (fun t : ℝ => fderiv ℝ Ψ ((s0 : ℂ) + (t : ℂ) * Complex.I) Complex.I) =
        fun t => fderiv ℝ (liftStream Ψ c₀) (ef s0 t) (rotL (ef s0 t)) :=
      funext fun t => dth_all h s0 t
    rw [e]
    have hd' : DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) (ef s0 (1 * t0)) := by
      rw [one_mul]; exact hd
    have := hasDerivAt_dline_snd hd'
    simp only [one_mul, one_smul] at this
    exact this
  rw [lapLP, a1.unique a2, b1.unique b2]
  abel

/-- The derivative of the planar stream is differentiable almost everywhere. -/
theorem ae_diff_fderiv_lift :
    ∀ᵐ x ∂(volume : Measure Point), DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) x := by
  obtain ⟨K, hK⟩ := h.lipschitz_fderiv_liftStream
  exact hK.ae_differentiableAt

end Trial

end ConvPt
end Karman.Wake

#print axioms Karman.Wake.ConvPt.trial_jets
#print axioms Karman.Wake.ConvPt.ae_diff_fderiv_lift
