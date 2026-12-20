import Karman.NormalAnalytic
import Karman.NormalError

namespace Karman.Wake

open Filter
open scoped Topology

/-- Every sufficiently small nonzero solution with nonnegative amplitude
is a positive rescaling of the locally unique normalized branch. -/
theorem normal_reverse {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ℝ → X →L[ℝ] Y) (B : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y)
    (v : X) (l w : ℝ) (ι : Z →L[ℝ] X) (ht : ContinuousAt T l) (hv : T l v = 0)
    (C : ℝ) (hc : 0 < C) (hi : ∀ z, ‖z‖ ≤ C * ‖T l (ι z)‖)
    (L W : ℝ → ℝ) (Q : ℝ → X)
    (hu : ∀ᶠ y in 𝓝 ((0 : ℝ), (0 : Z), l, w),
        let p := v + ι y.2.1
        T y.2.2.1 p + (y.2.2.2 - w) • B p + (y.1 * y.2.2.1) • N p p = 0 →
        y.2.2.1 = L y.1 ∧ y.2.2.2 = W y.1 ∧ p = Q y.1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t f x : ℝ) (z : Z),
      |t - l| < δ → |f - w| < δ → 0 ≤ x → x < δ → ‖x • v + ι z‖ < δ → x • v + ι z ≠ 0 →
      let y := x • v + ι z
      T t y + (f - w) • B y + t • N y y = 0 →
      0 < x ∧ t = L x ∧ f = W x ∧ y = x • Q x := by
  obtain ⟨ε, he, huniq⟩ := Metric.eventually_nhds_iff.mp hu
  obtain ⟨δ, hd, herr⟩ := normal_error T B N v l w ι ht hv C hc hi ε he
  refine ⟨min ε δ, lt_min he hd, ?_⟩
  intro t f x z htl hfw hx hxs hsize hy y hsol
  obtain ⟨htε, htδ⟩ := lt_min_iff.mp htl
  obtain ⟨hfε, hfδ⟩ := lt_min_iff.mp hfw
  obtain ⟨hpos, hz⟩ := herr t f x z htδ hfδ hx (lt_min_iff.mp hsize).2 hy hsol
  have hdist : dist (x, x⁻¹ • z, t, f) ((0 : ℝ), (0 : Z), l, w) < ε := by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx,
      dist_zero_right, Real.dist_eq, Real.dist_eq]
    exact max_lt (lt_min_iff.mp hxs).1 (max_lt hz (max_lt htε hfε))
  let p := v + ι (x⁻¹ • z)
  have hscale : x • p = y := by
    dsimp only [p, y]
    rw [smul_add, map_smul, smul_inv_smul₀ hpos.ne']
  have hnorm := (normal_scale T B N p x t w f hpos.ne').mp (by rwa [hscale])
  obtain ⟨hL, hW, hQ⟩ := huniq hdist hnorm
  exact ⟨hpos, hL, hW, hscale.symm.trans (congrArg (x • ·) hQ)⟩

#print axioms normal_reverse

end Karman.Wake
