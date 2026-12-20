import Karman.IncSymbol
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace Karman.Wake

open MeasureTheory

/-- The two squared incident-field multipliers share the energy of a unit test. -/
theorem inc_symbol_energy (l b z : ℝ) (hl : 0 < l) (f : ℂ → ℝ)
    (hi : Integrable (fun k => f k ^ 2)) (hf : (∫ k, f k ^ 2) ≤ 1)
    (hz : z^2 ≤ ∫ k : ℂ, (k.im^2 / Real.sqrt ((k.re^2+k.im^2)^2+l^2*k.re^2))^2 * f k ^ 2)
    (hb : b^2 ≤ ∫ k : ℂ, (k.re / Real.sqrt ((k.re^2+k.im^2)^2+l^2*k.re^2))^2 * f k ^ 2) :
    z^2 + l^2*b^2 ≤ 1 := by
  let q (k : ℂ) := Real.sqrt ((k.re^2+k.im^2)^2+l^2*k.re^2)
  let A (k : ℂ) := (k.im^2 / q k)^2 * f k ^ 2
  let B (k : ℂ) := (k.re / q k)^2 * f k ^ 2
  have hbound (k : ℂ) : A k + l^2 * B k ≤ f k ^ 2 := by
    have hs : (k.im^2 / q k)^2 + l^2 * (k.re / q k)^2 ≤ 1 := by
      by_cases hk : 0 < k.re^2 + k.im^2
      · exact (inc_symbol l k.re k.im hl hk).2.2.2.2.2.2.1
      · have he : k.re^2 + k.im^2 = 0 := le_antisymm (le_of_not_gt hk) (by positivity)
        have hr : k.re^2 = 0 := le_antisymm
          ((le_add_of_nonneg_right (sq_nonneg k.im)).trans he.le) (sq_nonneg _)
        have hzero : q k = 0 := by
          unfold q
          rw [he, hr]
          simp
        simp [hzero]
    unfold A B
    rw [← mul_assoc (l^2), ← add_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) hs
  have hA (k : ℂ) : 0 ≤ A k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB (k : ℂ) : 0 ≤ l^2 * B k :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hq : AEStronglyMeasurable q volume :=
    (show Continuous q by unfold q; fun_prop).aestronglyMeasurable
  have iA : Integrable A := by
    refine hi.mono_nonneg ?_ (ae_of_all _ hA) (ae_of_all _ fun k =>
      (le_add_of_nonneg_right (hB k)).trans (hbound k))
    exact (((Complex.continuous_im.pow 2).aestronglyMeasurable.div₀ hq).pow 2).mul hi.1
  have iB : Integrable (fun k => l^2 * B k) := by
    refine hi.mono_nonneg ?_ (ae_of_all _ hB) (ae_of_all _ fun k =>
      (le_add_of_nonneg_left (hA k)).trans (hbound k))
    exact (((Complex.continuous_re.aestronglyMeasurable.div₀ hq).pow 2).mul hi.1).const_mul _
  calc
    z^2 + l^2*b^2 ≤ (∫ k, A k) + l^2 * ∫ k, B k :=
      add_le_add hz (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
    _ = ∫ k, A k + l^2 * B k := by rw [integral_add iA iB, integral_const_mul]
    _ ≤ ∫ k, f k ^ 2 := integral_mono (iA.fun_add iB) hi hbound
    _ ≤ 1 := hf

#print axioms inc_symbol_energy

end Karman.Wake
