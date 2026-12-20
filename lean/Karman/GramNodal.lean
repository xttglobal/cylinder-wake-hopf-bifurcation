import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Karman.Wake

open MeasureTheory

/-- The squared mass of a nodal expansion minus its weighted nodal mass is
the quadratic form of the difference between the Gram and weight matrices. -/
theorem gram_nodal {ι : Type} [Fintype ι] [DecidableEq ι] (L : ι → ℝ → ℝ)
    (w : ι → ℝ) (x : ι → ℂ) (p : ℝ → ℂ) (A : ι → ι → ℝ)
    (hl : ∀ i, Continuous (L i))
    (hp : ∀ t, p t = ∑ i, (L i t : ℂ) * x i)
    (ha : ∀ i j, A i j = (∫ t in Set.Icc (0 : ℝ) 1, L i t * L j t) -
      if i = j then w i else 0) :
    ((↑(∫ t in Set.Icc (0 : ℝ) 1, ‖p t‖ ^ 2) : ℂ) - ↑(∑ i, w i * ‖x i‖ ^ 2)) =
      ∑ i, ∑ j, (A i j : ℂ) * star (x i) * x j := by
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  let f (i j : ι) (t : ℝ) : ℂ := ((L i t * L j t : ℝ) : ℂ) * star (x i) * x j
  have hpt (t : ℝ) : ((‖p t‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, f i j t := by
    rw [hsq, hp]
    simp only [f, Complex.star_def, map_sum, map_mul, Complex.conj_ofReal,
      Finset.sum_mul_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ac_rfl
  have hint (i j : ι) : Integrable (f i j) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hc : Continuous (f i j) :=
      ((Complex.continuous_ofReal.comp ((hl i).mul (hl j))).mul continuous_const).mul
        continuous_const
    exact hc.integrableOn_Icc
  rw [← integral_complex_ofReal, funext hpt,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j)),
    Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  simp only [f, integral_mul_const, integral_complex_ofReal, ha, Complex.ofReal_sub,
    sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, Complex.ofReal_mul, hsq, mul_assoc]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

#print axioms gram_nodal

end Karman.Wake
