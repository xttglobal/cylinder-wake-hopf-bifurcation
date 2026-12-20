import Karman.Response
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Mean response errors

In §7 the fixed and changed means are first tested against the same two
portable modes. Replacing these modes then gives one additional complex
error. All the separate output bounds here are in rotated millionths.
-/

namespace Karman.Wake

private theorem mean_tail_terms {x r s y : ℂ}
    (hx : ‖x‖ ≤ 0.4161) (hr : ‖r‖ ≤ 16.41 * 0.0026)
    (hs : ‖s‖ ≤ 0.00628 * 0.154) (hy : ‖y‖ ≤ 0.00821 * 0.0000004) :
    ‖x + r + s + y‖ ≤ 0.4161 + 16.41*0.0026 + 0.00628*0.154 + 0.00821*0.0000004 := by
  have h₁ := (norm_add_le x r).trans (add_le_add hx hr)
  have h₂ := (norm_add_le (x+r) s).trans (add_le_add h₁ hs)
  exact (norm_add_le _ y).trans (add_le_add h₂ hy)

/-- The operator estimate when the two contributions use a common domain. -/
theorem mean_tail {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R S : E →L[ℝ] ℂ) (v w : E) (h : ‖R v‖ ≤ 0.4161)
    (hr : ‖R‖ ≤ 16.41) (hw : ‖w‖ ≤ 0.0026)
    (hs : ‖S‖ ≤ 0.00628) (hv : ‖v+w‖ ≤ 0.154)
    (y : ℂ) (hy : ‖y‖ ≤ 0.00821 * 0.0000004) :
    ‖(R+S) (v+w) + y‖ ≤ 0.4161 + 16.41*0.0026 + 0.00628*0.154 + 0.00821*0.0000004 := by
  rw [add_apply, map_add R]
  exact mean_tail_terms h (R.le_of_opNorm_le_of_le hr hw) (S.le_of_opNorm_le_of_le hs hv) hy

/-- For the actual split, `L₀` and `L` are the portable and fitted pairings.
The fixed-mean error is priced on all of `M₀`. Only the change `δ` is split
into its total inner part `w`, bounded exterior part `b` and plane field `a`.
The three operators include the rotation and change of units. -/
theorem mean_tail_split {M E F G : Type} [AddCommGroup M] [Module ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L₀ L : M →ₗ[ℝ] ℂ) (M₀ δ : M)
    (R : E →L[ℝ] ℂ) (S : F →L[ℝ] ℂ) (T : G →L[ℝ] ℂ) (w : E) (b : F) (a : G)
    (hfixed : ‖rotate (L M₀ - L₀ M₀)‖ ≤ 0.4161)
    (hsplit : rotate (L δ - L₀ δ) = R w + S b + T a)
    (hr : ‖R‖ ≤ 16.41) (hw : ‖w‖ ≤ 0.0026)
    (hs : ‖S‖ ≤ 0.00628) (hb : ‖b‖ ≤ 0.154)
    (ht : ‖T‖ ≤ 0.00821) (ha : ‖a‖ ≤ 0.0000004) :
    ‖rotate (L (M₀+δ) - L₀ M₀ - L₀ δ)‖ ≤
      0.4161 + 16.41*0.0026 + 0.00628*0.154 + 0.00821*0.0000004 := by
  have hadd (x y : ℂ) : rotate (x + y) = rotate x + rotate y := by
    simp only [rotate, mul_add]
  have heq : L (M₀+δ) - L₀ M₀ - L₀ δ = (L M₀ - L₀ M₀) + (L δ - L₀ δ) := by
    rw [map_add]
    ring
  rw [heq, hadd, hsplit, ← add_assoc, ← add_assoc]
  exact mean_tail_terms hfixed (R.le_of_opNorm_le_of_le hr hw)
    (S.le_of_opNorm_le_of_le hs hb) (T.le_of_opNorm_le_of_le ht ha)

private theorem coord_add {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x + y| ≤ a + b :=
  (abs_add_le x y).trans (add_le_add hx hy)

/-- Fixed mean. The source enclosure includes the displacement of the
midpoint from the quoted centre. The other four terms are the trial,
adjoint residual on the correction, steady change and exterior errors
of the signed comparison (`mean-sharp.txt`), rounded outwards. -/
theorem mean_fixed {A source trial residual steady exterior : ℂ} {E : ℝ}
    (hsum : rotate A = source + trial + residual + steady + exterior)
    (hE : E ≤ 0.019)
    (hs : |source.re - 1.74215| ≤ 0.000012 ∧ |source.im + 6.2822| ≤ 0.000087)
    (ht : |trial.re| ≤ 0.01551 ∧ |trial.im| ≤ 0.13661)
    (hr : |residual.re| ≤ 2.527 * E ∧ |residual.im| ≤ 51.74 * E)
    (hg : |steady.re| ≤ 0.000271 ∧ |steady.im| ≤ 0.000337)
    (hx : |exterior.re| ≤ 0.055905 ∧ |exterior.im| ≤ 0.234782) :
    |(rotate A).re - 1.74215| ≤ 0.12 ∧ |(rotate A).im + 6.2822| ≤ 1.36 := by
  have hre := hr.1.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  have him := hr.2.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  rw [hsum]
  simp only [Complex.add_re, Complex.add_im]
  constructor
  · rw [show source.re + trial.re + residual.re + steady.re + exterior.re - 1.74215 =
        source.re - 1.74215 + trial.re + residual.re + steady.re + exterior.re by ring]
    exact (coord_add (coord_add (coord_add (coord_add hs.1 ht.1) hre) hg.1) hx.1).trans
      (by norm_num)
  · rw [show source.im + trial.im + residual.im + steady.im + exterior.im + 6.2822 =
        source.im + 6.2822 + trial.im + residual.im + steady.im + exterior.im by ring]
    exact (coord_add (coord_add (coord_add (coord_add hs.2 ht.2) him) hg.2) hx.2).trans
      (by norm_num)

/-- Changed mean. The direct force, inner dual error, exterior tuple
and incident field are the four terms of the second row of `incident.txt`.
Here `E` includes the inner contribution of the plane solution. -/
theorem mean_changed {B force residual exterior incident : ℂ} {E : ℝ}
    (hsum : rotate B = force + residual + exterior + incident)
    (hE : E ≤ 0.0026)
    (hf : |force.re| ≤ 0.01734 ∧ |force.im| ≤ 0.01408)
    (hr : |residual.re| ≤ 2.527 * E ∧ |residual.im| ≤ 51.74 * E)
    (hx : |exterior.re| ≤ 0.013202 ∧ |exterior.im| ≤ 0.055442)
    (ha : |incident.re| ≤ 0.004119 ∧ |incident.im| ≤ 0.004119) :
    |(rotate B).re| ≤ 0.042 ∧ |(rotate B).im| ≤ 0.21 := by
  have hre := hr.1.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  have him := hr.2.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  rw [hsum]
  simp only [Complex.add_re, Complex.add_im]
  exact ⟨(coord_add (coord_add (coord_add hf.1 hre) hx.1) ha.1).trans (by norm_num),
    (coord_add (coord_add (coord_add hf.2 him) hx.2) ha.2).trans (by norm_num)⟩

#print axioms mean_tail
#print axioms mean_tail_split
#print axioms mean_fixed
#print axioms mean_changed

end Karman.Wake
