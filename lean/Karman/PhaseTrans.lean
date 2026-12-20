import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! Transversality in phase coordinates from the projected eigenvalue equation. -/

namespace Karman.Wake
open scoped Topology

/-- At the crossing, the projection kills the variation of the eigenvector
and the vanishing spectral gap kills the variation of the scalar amplitude. -/
theorem phase_trans {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ℝ → X →L[ℝ] Y) (P : Y →L[ℝ] ℂ) (v : ℝ → X) (μ : ℝ → ℂ)
    (l w : ℝ) (ht : DifferentiableAt ℝ T l) (hv : DifferentiableAt ℝ v l)
    (hm : DifferentiableAt ℝ μ l) (hl : μ l = (w : ℂ) * Complex.I)
    (hp : ∀ x, P (T l x) = 0)
    (a : ℝ → ℂ) (ha : DifferentiableAt ℝ a l) (h1 : a l = 1)
    (he : ∀ᶠ s in 𝓝 l, P (T s (v s)) = ((w : ℂ) * Complex.I - μ s) * a s) :
    P (deriv T l (v l)) = -deriv μ l := by
  change (fun s => P (T s (v s))) =ᶠ[𝓝 l] (fun s => ((w : ℂ) * Complex.I - μ s) * a s) at he
  have hleft : HasDerivAt (fun s => P (T s (v s)))
      (P (deriv T l (v l) + T l (deriv v l))) l :=
    P.hasFDerivAt.comp_hasDerivAt l (ht.hasDerivAt.clm_apply hv.hasDerivAt)
  have hright := (hm.hasDerivAt.const_sub ((w : ℂ) * Complex.I)).fun_mul ha.hasDerivAt
  have h := he.deriv_eq
  rw [hleft.deriv, hright.deriv, map_add, hp, add_zero, hl, sub_self, zero_mul,
    add_zero, h1, mul_one] at h
  exact h

#print axioms phase_trans

end Karman.Wake
