import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach

/-! Analytic continuation of a continuous family of steady solutions. -/

namespace Karman.Wake

open Filter
open scoped Topology ContDiff

/-- A nonsingular steady solution has a local analytic branch. Continuity
within the parameter set suffices to identify the given family with it. -/
theorem steady_ift {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (S : Set ℝ) (l : ℝ) (hl : l ∈ S) (a : ℝ → X) (ha : ContinuousWithinAt a S l)
    (R : ℝ → X → Y) (hR : AnalyticAt ℝ (Function.uncurry R) (l, a l))
    (hsol : ∀ᶠ t in 𝓝[S] l, R t (a t) = 0) (L : X →L[ℝ] Y)
    (hd : HasFDerivAt (R l) L (a l)) (hb : Function.Bijective L) :
    ∃ A : ℝ → X, AnalyticAt ℝ A l ∧ (∀ᶠ t in 𝓝 l, R t (A t) = 0) ∧
      (∀ᶠ t in 𝓝[S] l, a t = A t) := by
  have hzero : R l (a l) = 0 := hsol.self_of_nhdsWithin hl
  have hc : ContDiffAt ℝ ω (Function.uncurry R) (l, a l) := hR.contDiffAt
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)
  have hi : ((fderiv ℝ (Function.uncurry R) (l, a l)).comp
      (ContinuousLinearMap.inr ℝ ℝ X)).IsInvertible := by
    refine ⟨e, hd.unique ?_⟩
    exact hR.differentiableAt.hasFDerivAt.comp (a l) (hasFDerivAt_prodMk_right l (a l))
  refine ⟨hc.implicitFunction (by simp) hi,
    (hc.contDiffAt_implicitFunction (by simp) hi).analyticAt, ?_, ?_⟩
  · exact (hc.eventually_apply_implicitFunction (by simp) hi).mono fun _ h => h.trans hzero
  · have hpath : Tendsto (fun t => (t, a t)) (𝓝[S] l) (𝓝 (l, a l)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ha
    filter_upwards [hsol, hpath.eventually
      (hc.eventually_apply_eq_iff_implicitFunction (by simp) hi)] with t ht he
    exact (he.mp (ht.trans hzero.symm)).symm

/-- Joint analyticity of the steady residual with quadratic nonlinearity. -/
theorem steady_poly {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c d : Y) (L M : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y) (l : ℝ) (a : X) :
    AnalyticAt ℝ (Function.uncurry fun (t : ℝ) (x : X) =>
      c + L x + t • (d + M x + N x x)) (l, a) := by
  have hx := analyticAt_snd (𝕜 := ℝ) (p := (l, a))
  have hL := (analyticAt_const (v := c)).add ((L.analyticAt _).comp hx)
  have hM := (analyticAt_const (v := d)).add ((M.analyticAt _).comp hx)
  have hN := (N.analyticAt_bilinear _).comp₂ hx hx
  exact hL.add (analyticAt_fst.smul (hM.add hN))

#print axioms steady_ift
#print axioms steady_poly

end Karman.Wake
