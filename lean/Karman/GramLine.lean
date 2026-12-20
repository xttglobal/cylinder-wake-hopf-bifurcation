import Karman.GramNodal
import Karman.GramOne
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

namespace Karman.Wake

open MeasureTheory

/-- Lagrange interpolation of the real and imaginary parts transfers the Gram
matrix bound to the quadrature error for the squared norm on the unit interval. -/
theorem gram_line {ι : Type} [Fintype ι] [DecidableEq ι] (z w : ι → ℝ)
    (p r : Polynomial ℝ) (f : ℝ → ℂ) (A : ι → ι → ℝ) (e m : ℝ)
    (hz : Function.Injective z) (hp : p.degree < Fintype.card ι) (hr : r.degree < Fintype.card ι)
    (hf : ∀ t, f t = ((p.eval t : ℝ) : ℂ) + ((r.eval t : ℝ) : ℂ) * Complex.I)
    (ha : ∀ i j, A i j = (∫ t in Set.Icc (0 : ℝ) 1, (Lagrange.basis Finset.univ z i).eval t *
      (Lagrange.basis Finset.univ z j).eval t) - if i = j then w i else 0)
    (he : 0 ≤ e) (hm : 0 < m) (hw : ∀ i, m ≤ w i)
    (hA : (∑ i, ∑ j, A i j ^ 2) ≤ e ^ 2) :
    |(∫ t in Set.Icc (0 : ℝ) 1, ‖f t‖ ^ 2) - ∑ i, w i * ‖f (z i)‖ ^ 2| ≤
      (e / m) * ∑ i, w i * ‖f (z i)‖ ^ 2 := by
  let L (i : ι) (t : ℝ) := (Lagrange.basis Finset.univ z i).eval t
  have hinterp (q : Polynomial ℝ) (hq : q.degree < Fintype.card ι) (t : ℝ) :
      ((q.eval t : ℝ) : ℂ) = ∑ i, (L i t : ℂ) * ((q.eval (z i) : ℝ) : ℂ) := by
    have hd : q.degree < (Finset.univ : Finset ι).card := by
      rwa [Finset.card_univ]
    have h := congrArg (fun b : Polynomial ℝ => ((b.eval t : ℝ) : ℂ))
      (Lagrange.eq_interpolate hz.injOn hd)
    simpa only [L, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Complex.ofReal_sum, Complex.ofReal_mul, mul_comm] using h
  have hnodal (t : ℝ) : f t = ∑ i, (L i t : ℂ) * f (z i) := by
    rw [hf, hinterp p hp t, hinterp r hr t, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hf, mul_add, mul_assoc]
  have hgram := gram_nodal L w (fun i => f (z i)) f A
    (fun i => (Lagrange.basis Finset.univ z i).continuous) hnodal ha
  have hbound := gram_one A w (fun i => f (z i)) e m he hm hw hA
  rw [← hgram, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hbound
  exact hbound

#print axioms gram_line

end Karman.Wake
