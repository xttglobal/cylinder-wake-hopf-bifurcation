import Mathlib.Analysis.Analytic.Constructions

/-! Analyticity and amplitude scaling of the normalized wake equation. -/

namespace Karman.Wake

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The normalized residual is jointly analytic even at zero amplitude. -/
theorem normal_analytic {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ℝ → X →L[ℝ] Y) (B : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y)
    (v : X) (l w : ℝ) (ι : Z →L[ℝ] X) (ht : AnalyticAt ℝ T l) :
    AnalyticAt ℝ (fun x : ℝ × Z × ℝ × ℝ =>
      let p := v + ι x.2.1
      T x.2.2.1 p + (x.2.2.2 - w) • B p + (x.1 * x.2.2.1) • N p p) (0, 0, l, w) := by
  let a : ℝ × Z × ℝ × ℝ := (0, 0, l, w)
  have hs := analyticAt_snd (𝕜 := ℝ) (p := a)
  have hl := analyticAt_fst.comp (analyticAt_snd.comp hs)
  have hf := analyticAt_snd.comp (analyticAt_snd.comp hs)
  have hp : AnalyticAt ℝ (fun x : ℝ × Z × ℝ × ℝ => v + ι x.2.1) a :=
    analyticAt_const.add ((ι.analyticAt _).comp (analyticAt_fst.comp hs))
  have hT := ((ContinuousLinearMap.id ℝ (X →L[ℝ] Y)).analyticAt_bilinear _).comp₂
    (ht.comp_of_eq hl rfl) hp
  have hB := (hf.sub (analyticAt_const (v := w))).smul ((B.analyticAt _).comp hp)
  have hN := (analyticAt_fst.mul hl).smul ((N.analyticAt_bilinear _).comp₂ hp hp)
  exact (hT.add hB).add hN

/-- For nonzero amplitude, normalization preserves the zero set. -/
theorem normal_scale (T : ℝ → X →L[ℝ] Y) (B : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y)
    (p : X) (x l w f : ℝ) (hx : x ≠ 0) :
    T l (x • p) + (f - w) • B (x • p) + l • N (x • p) (x • p) = 0 ↔
      T l p + (f - w) • B p + (x * l) • N p p = 0 := by
  simp only [map_smul, ContinuousLinearMap.smul_apply]
  rw [smul_comm (f - w) x, smul_comm l x, smul_comm l x, ← mul_smul x l,
    ← smul_add, ← smul_add, smul_eq_zero_iff_right hx]

#print axioms normal_analytic
#print axioms normal_scale

end Karman.Wake
