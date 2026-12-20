import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Basic

/-! The length and frequency columns of the reduced first Fourier equation. -/

namespace Karman.Wake

/-- The real part determines the length increment, then the imaginary part
determines the frequency increment. -/
theorem jacobian_equiv (m : ℂ) (hm : m.re ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ, ∀ a b : ℝ, e (a,b) = -(a • m) + b • Complex.I := by
  let J : (ℝ × ℝ) →L[ℝ] ℂ :=
    -((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight m) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I
  have hJ (x : ℝ × ℝ) : J x = -(x.1 • m) + x.2 • Complex.I := rfl
  let K := fun z : ℂ => (-z.re / m.re, z.im - z.re / m.re * m.im)
  have hleft : Function.LeftInverse K J := by
    intro x
    apply Prod.ext <;>
      simp only [K, hJ, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.I_re, Complex.I_im,
        mul_zero, add_zero, mul_one, neg_neg, neg_div, mul_div_cancel_right₀ _ hm] <;> ring
  have hright : Function.RightInverse K J := by
    intro z
    apply Complex.ext <;>
      simp only [K, hJ, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.I_re, Complex.I_im,
        mul_zero, add_zero, mul_one, neg_div, neg_mul, neg_neg, div_mul_cancel₀ _ hm] <;> ring
  exact ⟨{ toLinearMap := J.toLinearMap
           invFun := K
           left_inv := hleft
           right_inv := hright
           continuous_toFun := J.continuous
           continuous_invFun := by unfold K; fun_prop }, fun a b => hJ (a,b)⟩

/-- At zero squared amplitude, the derivative in length and frequency is invertible. -/
theorem reduced_system {F : (ℝ × ℝ × ℝ) → ℂ} {l w : ℝ}
    {d : (ℝ × ℝ × ℝ) →L[ℝ] ℂ} {m g : ℂ}
    (hd : HasFDerivAt F d (0,l,w))
    (he : ∀ t, d t = t.1 • g - t.2.1 • m + t.2.2 • Complex.I) (hm : m.re ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ, HasFDerivAt (fun x : ℝ × ℝ => F (0,x)) e.toContinuousLinearMap (l,w) := by
  obtain ⟨e, h⟩ := jacobian_equiv m hm
  let i := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hj : e.toContinuousLinearMap = d.comp i := by
    apply ContinuousLinearMap.ext
    rintro ⟨a,b⟩
    change e (a,b) = d (0,a,b)
    rw [h, he]
    simp only [zero_smul, zero_sub]
  refine ⟨e, ?_⟩
  rw [hj]
  exact hd.comp (l,w) i.hasFDerivAt

#print axioms jacobian_equiv
#print axioms reduced_system

end Karman.Wake
