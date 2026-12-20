import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! The normalized scalar amplitude of the projected eigenbranch. -/

namespace Karman.Wake
open scoped Topology

/-- Projecting the real eigenvector equation through a functional intertwining
the quarter-turn with multiplication by `I` factors out the spectral gap. -/
theorem eigen_curve {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l w : ℝ) (μ : ℝ → ℂ) (T : ℝ → X →L[ℝ] F) (B : X →L[ℝ] F)
    (P : F →L[ℝ] ℂ) (v : ℝ → X) (J : F →L[ℝ] F)
    (he : μ l = (w : ℂ) * Complex.I) (hv : DifferentiableAt ℝ v l)
    (hp : P (B (v l)) = Complex.I)
    (hj : ∀ x, P (J x) = Complex.I * P x)
    (h : ∀ᶠ s in 𝓝 l, T s (v s) =
      ((w : ℂ) * Complex.I - μ s).im • B (v s) -
      ((w : ℂ) * Complex.I - μ s).re • J (B (v s))) :
    T l (v l) = 0 ∧ ∃ α : ℝ → ℂ, DifferentiableAt ℝ α l ∧ α l = 1 ∧
      ∀ᶠ s in 𝓝 l, P (T s (v s)) = ((w : ℂ) * Complex.I - μ s) * α s := by
  refine ⟨?_, fun s => -Complex.I * P (B (v s)), ?_, ?_, ?_⟩
  · simpa [he] using h.self_of_nhds
  · exact ((P.comp B).differentiableAt.comp l hv).const_mul (-Complex.I)
  · simp [hp]
  · have gap (z : ℂ) : (z.im : ℂ) - z.re * Complex.I = z * -Complex.I := by
      apply Complex.ext <;> simp
    refine h.mono fun s hs => ?_
    rw [hs, map_sub, map_smul, map_smul, hj, Complex.real_smul, Complex.real_smul,
      ← mul_assoc, ← sub_mul, gap, mul_assoc]

#print axioms eigen_curve

end Karman.Wake
