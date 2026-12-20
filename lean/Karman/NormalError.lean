import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- For small nonzero solutions, the component transverse to the principal
mode is small compared with the amplitude, which is necessarily positive. -/
theorem normal_error {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ℝ → X →L[ℝ] Y) (B : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y)
    (v : X) (l w : ℝ) (ι : Z →L[ℝ] X) (ht : ContinuousAt T l) (hv : T l v = 0)
    (C : ℝ) (hc : 0 < C) (hi : ∀ z, ‖z‖ ≤ C * ‖T l (ι z)‖) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (t f x : ℝ) (z : Z),
      |t - l| < δ → |f - w| < δ → 0 ≤ x → ‖x • v + ι z‖ < δ → x • v + ι z ≠ 0 →
      let y := x • v + ι z
      T t y + (f - w) • B y + t • N y y = 0 →
      0 < x ∧ ‖x⁻¹ • z‖ < ε := by
  intro ε he
  -- Fix the first argument of the quadratic term at the solution.
  let F : ℝ × ℝ × X → X →L[ℝ] Y := fun p =>
    T p.1 + (p.2.1 - w) • B + p.1 • N p.2.2
  have hF : ContinuousAt F (l, w, 0) :=
    (ht.fst'.add ((continuousAt_snd.fst.sub continuousAt_const).smul continuousAt_const)).add
      (continuousAt_fst.smul N.continuous.continuousAt.snd'.snd')
  have hF₀ : F (l, w, 0) = T l := by simp [F]
  have hV : 0 < ‖v‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hK := add_pos_of_pos_of_nonneg hV (mul_nonneg he.le (norm_nonneg ι))
  obtain ⟨δ, hd, hclose⟩ := Metric.continuousAt_iff.mp hF _ (div_pos he (mul_pos hc hK))
  refine ⟨δ, hd, ?_⟩
  intro t f x z htl hfw hx hsize hy y hsol
  have hp : dist (t, f, y) (l, w, (0 : X)) < δ := by
    simpa only [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right] using
      And.intro htl (And.intro hfw hsize)
  have hsmall := hclose hp
  rw [hF₀, dist_comm, dist_eq_norm, lt_div_iff₀ (mul_pos hc hK)] at hsmall
  have hFy : F (t, f, y) y = 0 := hsol
  have hlin : (T l - F (t, f, y)) y = T l (ι z) := by
    rw [sub_apply, hFy, sub_zero]
    dsimp only [y]
    rw [map_add, map_smul, hv, smul_zero, zero_add]
  have hz : ‖z‖ ≤ C * (‖T l - F (t, f, y)‖ * ‖y‖) := by
    have hzi := hi z
    rw [← hlin] at hzi
    exact hzi.trans (mul_le_mul_of_nonneg_left ((T l - F (t, f, y)).le_opNorm y) hc.le)
  have hnorm : ‖y‖ ≤ x * ‖v‖ + ‖ι‖ * ‖z‖ := by
    rw [← norm_smul_of_nonneg hx]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (ι.le_opNorm z))
  -- The term containing ‖ι‖ cancels after multiplying the two bounds.
  have hlt : ‖z‖ < x * ε := by
    apply (mul_lt_mul_iff_left₀ hV).mp
    linarith only [mul_le_mul_of_nonneg_right hz hK.le,
      mul_lt_mul_of_pos_right hsmall (norm_pos_iff.mpr hy),
      mul_le_mul_of_nonneg_left hnorm he.le, mul_nonneg hx he.le]
  have hpos := pos_of_mul_pos_left ((norm_nonneg z).trans_lt hlt) he.le
  refine ⟨hpos, (mul_lt_mul_iff_right₀ hpos).mp ?_⟩
  rwa [← norm_smul_of_nonneg hx, smul_inv_smul₀ hpos.ne']

#print axioms normal_error

end Karman.Wake
