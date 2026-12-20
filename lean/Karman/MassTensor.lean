import Karman.MassMoment
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Polynomial

namespace Karman.Wake

open MeasureTheory

/-- The squared mass of a tensor expansion on the unit square is the quadratic
form obtained by multiplying the two axis moments entrywise. -/
theorem mass_tensor {ι : Type} [Fintype ι] (P Q : ι → Polynomial ℝ) (a : ι → ℝ)
    (hp : ∀ i, (P i).degree < 18) (hq : ∀ i, (Q i).degree < 18) :
    (∫ t in Set.Icc (0 : ℝ) 1, ∫ u in Set.Icc (0 : ℝ) 1,
      (∑ i, a i * (P i).eval t * (Q i).eval u) ^ 2) =
    ∑ i, ∑ j, a i * a j * massMoment (P i) (P j) * massMoment (Q i) (Q j) := by
  let I := Set.Icc (0 : ℝ) 1
  let e (i : ι) (t u : ℝ) := a i * (P i).eval t * (Q i).eval u
  let f (i j : ι) (t u : ℝ) := e i t u * e j t u
  have he (i : ι) : Continuous (Function.uncurry (e i)) :=
    ((continuous_const (y := a i)).mul ((P i).continuous.comp continuous_fst)).mul
      ((Q i).continuous.comp continuous_snd)
  have hc (i j : ι) : Continuous (Function.uncurry (f i j)) := (he i).mul (he j)
  have hsum (g : ι → ι → ℝ → ℝ) (hg : ∀ i j, Integrable (g i j) (volume.restrict I)) :
      (∫ x in I, ∑ i, ∑ j, g i j x) = ∑ i, ∑ j, ∫ x in I, g i j x := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hg i j)
  have hinner (t : ℝ) : (∫ u in I, (∑ i, e i t u) ^ 2) =
      ∑ i, ∑ j, ∫ u in I, f i j t u := by
    simp only [pow_two, Finset.sum_mul_sum]
    refine hsum (fun i j => f i j t) fun i j => ?_
    exact ((hc i j).comp ((continuous_const (y := t)).prodMk continuous_id)).integrableOn_Icc
  have houter (i j : ι) : Integrable (fun t => ∫ u in I, f i j t u) (volume.restrict I) :=
    (continuous_parametric_integral_of_continuous (μ := volume) (hc i j)
      (s := I) isCompact_Icc).integrableOn_Icc
  rw [funext hinner, hsum (fun i j t => ∫ u in I, f i j t u) houter]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mass_product (P i) (P j) (Q i) (Q j) (a i) (a j) (hp i) (hp j) (hq i) (hq j)

#print axioms mass_tensor

end Karman.Wake
