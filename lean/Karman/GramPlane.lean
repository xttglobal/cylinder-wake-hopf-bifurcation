import Karman.GramTwo
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Karman.Wake

open MeasureTheory

/-- Integrate the first coordinate's quadrature error and combine it with
the second coordinate's error at the nodes. -/
theorem gram_plane {ι : Type} [Fintype ι] (w z : ι → ℝ) (p : ℝ → ℝ → ℂ) (e m M q : ℝ)
    (hm : 0 < m) (hM : m ≤ M) (he : 0 ≤ e)
    (hw : ∀ i, 0 ≤ w i) (hp : Continuous (Function.uncurry p))
    (hx : ∀ y, |(∫ x in Set.Icc (0 : ℝ) 1, ‖p x y‖ ^ 2) - ∑ i, w i * ‖p (z i) y‖ ^ 2| ≤
      e / m * ∑ i, w i * ‖p (z i) y‖ ^ 2)
    (hy : ∀ i, |(∫ y in Set.Icc (0 : ℝ) 1, ‖p (z i) y‖ ^ 2) -
      ∑ j, w j * ‖p (z i) (z j)‖ ^ 2| ≤ e / m * ∑ j, w j * ‖p (z i) (z j)‖ ^ 2)
    (hq : e * (2 * M + e) / m ^ 2 ≤ q) :
    let t := ∑ i, w i * ∑ j, w j * ‖p (z i) (z j)‖ ^ 2
    |(∫ y in Set.Icc (0 : ℝ) 1, ∫ x in Set.Icc (0 : ℝ) 1, ‖p x y‖ ^ 2) - t| ≤ q * t := by
  let I := Set.Icc (0 : ℝ) 1
  let A (i : ι) := ∫ y in I, ‖p (z i) y‖ ^ 2
  let B (i : ι) := ∑ j, w j * ‖p (z i) (z j)‖ ^ 2
  refine gram_two w A B _ _ e m M q hm hM he hw ?_ ?_ hy rfl hq
  · exact fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  let f (y : ℝ) := ∫ x in I, ‖p x y‖ ^ 2
  let g (y : ℝ) := ∑ i, w i * ‖p (z i) y‖ ^ 2
  have hc : Continuous (Function.uncurry fun y x => ‖p x y‖ ^ 2) :=
    (hp.comp continuous_swap).norm.pow 2
  have hf : Integrable f (volume.restrict I) :=
    (continuous_parametric_integral_of_continuous (μ := volume) hc
      (s := I) isCompact_Icc).integrableOn_Icc
  have hi (i : ι) : Integrable (fun y => w i * ‖p (z i) y‖ ^ 2) (volume.restrict I) := by
    have hpi : Continuous (p (z i)) :=
      hp.comp ((continuous_const (y := z i)).prodMk continuous_id)
    exact (continuous_const.mul (hpi.norm.pow 2)).integrableOn_Icc
  have hg : Integrable g (volume.restrict I) := integrable_finsetSum _ fun i _ => hi i
  have hsum : (∫ y in I, g y) = ∑ i, w i * A i := by
    unfold g A
    rw [integral_finsetSum _ fun i _ => hi i]
    simp only [integral_const_mul]
  rw [← hsum, ← integral_sub hf hg, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono (hf.sub hg).abs (hg.const_mul _) hx)

#print axioms gram_plane

end Karman.Wake
