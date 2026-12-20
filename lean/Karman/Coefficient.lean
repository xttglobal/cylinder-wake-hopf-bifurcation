import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic

open Filter
open scoped Topology

namespace Karman.Wake

/-- Differentiate the reduced Hopf equation along the branch, with squared amplitude
as parameter. The real crossing speed determines the parameter slope first. -/
theorem hopf_slopes {F : (ℝ × ℝ × ℝ) → ℂ} {L W : ℝ → ℝ} {a b : ℝ} {v g : ℂ}
    {d : (ℝ × ℝ × ℝ) →L[ℝ] ℂ}
    (hd : HasFDerivAt F d (0, L 0, W 0))
    (hf : ∀ t, d t = t.1 • g - t.2.1 • v + t.2.2 • Complex.I)
    (hz : ∀ᶠ s in 𝓝[≥] (0 : ℝ), F (s, L s, W s) = 0)
    (hl : HasDerivAt L a 0) (hw : HasDerivAt W b 0) (hv : 0 < v.re) :
    a = g.re / v.re ∧ b = v.im * a + -g.im := by
  have hpath := (hasDerivAt_id' (0 : ℝ)).prodMk (hl.prodMk hw)
  have hzero : HasDerivWithinAt (fun s => F (s, L s, W s)) 0 (Set.Ici 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      hz Set.self_mem_Ici
  have h : d (1, a, b) = 0 :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0)
      (hd.comp_hasDerivAt (f := fun s => (s, L s, W s)) 0 hpath).hasDerivWithinAt hzero
  rw [hf, one_smul] at h
  constructor
  · have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.I_re,
      mul_zero, add_zero, Complex.zero_re] at hr
    exact (eq_div_iff hv.ne').mpr (sub_eq_zero.mp hr).symm
  · have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, smul_eq_mul, Complex.I_im,
      mul_one, Complex.zero_im] at hi
    rw [add_comm, ← eq_neg_iff_add_eq_zero, neg_sub, mul_comm a, sub_eq_add_neg] at hi
    exact hi

#print axioms hopf_slopes

end Karman.Wake
