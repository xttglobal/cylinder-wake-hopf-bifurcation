import Karman.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Calculus along the log-polar coordinate lines, on the plane

`ef s t = (e^s cos t, e^s sin t)`. For `F : Point → E`:

* `hasDerivAt_line_fst`, `hasDerivAt_line_snd`: `∂_s F(ef s t) = DF(p) p`, `∂_t F(ef s (σt)) = σ DF(p) (rot p)`;
* `hasDerivAt_dline_fst`, `hasDerivAt_dline_snd`: the derivatives of `s ↦ DF(ef s t) (ef s t)` and
  `t ↦ DF(ef s (σt)) (rot (ef s (σt)))` where `DF` is differentiable at the point (second order);
* `clm_pt`: `L p = p₁ L e₁ + p₂ L e₂`.

Used for the pointwise identities of `ConvCart` (`notes/lean/convcart-pointwise-done.md`).
-/

noncomputable section
namespace Karman.Wake
namespace ConvPt
open Set Filter Topology

/-- `(e^s cos t, e^s sin t)`. -/
def ef (s t : ℝ) : Point := (Real.exp s * Real.cos t, Real.exp s * Real.sin t)

/-- Rotation by `π/2`: `(p₁, p₂) ↦ (−p₂, p₁)`. -/
def rotL : Point →L[ℝ] Point :=
  (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma rotL_apply (p : Point) : rotL p = (-p.2, p.1) := rfl

lemma rotL_rotL (p : Point) : rotL (rotL p) = -p := by
  rw [rotL_apply, rotL_apply]
  ext <;> simp

lemma hasDerivAt_ef_fst (s t : ℝ) : HasDerivAt (fun s => ef s t) (ef s t) s := by
  have h1 : HasDerivAt (fun s => Real.exp s * Real.cos t) (Real.exp s * Real.cos t) s :=
    (Real.hasDerivAt_exp s).mul_const _
  have h2 : HasDerivAt (fun s => Real.exp s * Real.sin t) (Real.exp s * Real.sin t) s :=
    (Real.hasDerivAt_exp s).mul_const _
  exact h1.prodMk h2

lemma hasDerivAt_ef_snd (s t σ : ℝ) :
    HasDerivAt (fun t => ef s (σ * t)) (σ • rotL (ef s (σ * t))) t := by
  have hl : HasDerivAt (fun t : ℝ => σ * t) σ t := by
    simpa using (hasDerivAt_id t).const_mul σ
  have hc : HasDerivAt (fun t => Real.cos (σ * t)) (-Real.sin (σ * t) * σ) t :=
    (Real.hasDerivAt_cos (σ * t)).comp t hl
  have hs : HasDerivAt (fun t => Real.sin (σ * t)) (Real.cos (σ * t) * σ) t :=
    (Real.hasDerivAt_sin (σ * t)).comp t hl
  have h := (hc.const_mul (Real.exp s)).prodMk (hs.const_mul (Real.exp s))
  have e : σ • rotL (ef s (σ * t)) =
      (Real.exp s * (-Real.sin (σ * t) * σ), Real.exp s * (Real.cos (σ * t) * σ)) := by
    refine Prod.ext ?_ ?_ <;> simp only [rotL_apply, ef, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring
  rw [e]
  exact h

lemma continuous_ef_fst (t : ℝ) : Continuous (fun s => ef s t) := by
  unfold ef; fun_prop

lemma continuous_ef_snd (s σ : ℝ) : Continuous (fun t => ef s (σ * t)) := by
  unfold ef; fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma hasDerivAt_line_fst {F : Point → E} {s t : ℝ} (hF : DifferentiableAt ℝ F (ef s t)) :
    HasDerivAt (fun s => F (ef s t)) (fderiv ℝ F (ef s t) (ef s t)) s :=
  hF.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_ef_fst s t)

lemma hasDerivAt_line_snd {F : Point → E} {s t σ : ℝ} (hF : DifferentiableAt ℝ F (ef s (σ * t))) :
    HasDerivAt (fun t => F (ef s (σ * t)))
      (σ • fderiv ℝ F (ef s (σ * t)) (rotL (ef s (σ * t)))) t := by
  have h := hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ef_snd s t σ)
  rw [map_smul] at h
  exact h

lemma hasDerivAt_dline_fst {F : Point → E} {s t : ℝ}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) (ef s t)) :
    HasDerivAt (fun s => fderiv ℝ F (ef s t) (ef s t))
      (fderiv ℝ (fderiv ℝ F) (ef s t) (ef s t) (ef s t) + fderiv ℝ F (ef s t) (ef s t)) s := by
  have h1 := hF.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_ef_fst s t)
  exact h1.clm_apply (hasDerivAt_ef_fst s t)

lemma hasDerivAt_dline_snd {F : Point → E} {s t σ : ℝ}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) (ef s (σ * t))) :
    HasDerivAt (fun t => fderiv ℝ F (ef s (σ * t)) (rotL (ef s (σ * t))))
      (σ • fderiv ℝ (fderiv ℝ F) (ef s (σ * t)) (rotL (ef s (σ * t))) (rotL (ef s (σ * t))) -
        σ • fderiv ℝ F (ef s (σ * t)) (ef s (σ * t))) t := by
  have h1 := hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ef_snd s t σ)
  have hr : HasDerivAt (fun t => rotL (ef s (σ * t))) (rotL (σ • rotL (ef s (σ * t)))) t :=
    rotL.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ef_snd s t σ)
  have h2 := h1.clm_apply hr
  refine h2.congr_deriv ?_
  simp only [Function.comp_apply, map_smul, rotL_rotL, map_neg, ContinuousLinearMap.smul_apply,
    smul_neg]
  abel

/-- A linear map on the plane through its values on the axes. -/
lemma clm_pt (L : Point →L[ℝ] E) (p : Point) : L p = p.1 • L (axis 0) + p.2 • L (axis 1) := by
  have e : p = p.1 • axis 0 + p.2 • axis 1 := by
    ext <;> simp [axis]
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul]

/-- The derivative of `y ↦ DF(y) v` where `DF` is differentiable. -/
lemma hasFDerivAt_fderiv_apply {F : Point → E} {x : Point}
    (h : DifferentiableAt ℝ (fderiv ℝ F) x) (v : Point) :
    HasFDerivAt (fun y => fderiv ℝ F y v) ((fderiv ℝ (fderiv ℝ F) x).flip v) x := by
  have := h.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  simpa using this

lemma partialD_of_hasFDerivAt {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Point → G} {f' : Point →L[ℝ] G} {x : Point}
    (h : HasFDerivAt f f' x) (i : Idx) : partialD i f x = f' (axis i) := by
  rw [partialD, h.fderiv]

end ConvPt
end Karman.Wake

#print axioms Karman.Wake.ConvPt.hasDerivAt_dline_snd
#print axioms Karman.Wake.ConvPt.clm_pt
