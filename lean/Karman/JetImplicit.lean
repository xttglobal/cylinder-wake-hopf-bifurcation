import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

/-! Differentiation of the selected interior zero of a scalar equation. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- The implicit branch stays in the open unit disk near the base point.
Uniqueness there identifies it with the selected root, without assuming
continuity of the selection. -/
theorem implicit_jet {j : ℝ → ℂ → ℂ} {t : ℝ → ℂ} {l : ℝ} {a b : ℂ}
    (ha : a ≠ 0) (ht : ‖t l‖ < 1) (hz : j l (t l) = 0)
    (hu : ∀ᶠ x in 𝓝 l, ∀ z : ℂ, ‖z‖ < 1 → j x z = 0 → t x = z)
    (d : (ℝ × ℂ) →L[ℝ] ℂ) (hd : HasStrictFDerivAt (Function.uncurry j) d (l, t l))
    (he : ∀ x, d x = x.1 • b + a * x.2) :
    HasDerivAt t (-b / a) l := by
  let A := d ∘L ContinuousLinearMap.inr ℝ ℝ ℂ
  have hA (z : ℂ) : A z = a * z := by
    change d (0, z) = _
    simp only [he, zero_smul, zero_add]
  have hi : A.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := a⁻¹ • ContinuousLinearMap.id ℝ ℂ)
    · apply ContinuousLinearMap.ext
      intro z
      change A (a⁻¹ * z) = z
      rw [hA, mul_inv_cancel_left₀ ha]
    · apply ContinuousLinearMap.ext
      intro z
      change a⁻¹ * A z = z
      rw [hA, inv_mul_cancel_left₀ ha]
  let ψ := hd.implicitFunctionOfProdDomain hi
  have hψ : Tendsto ψ (𝓝 l) (𝓝 (t l)) := hd.tendsto_implicitFunctionOfProdDomain hi
  have heq : t =ᶠ[𝓝 l] ψ := by
    filter_upwards [hu, hψ.norm.eventually_lt_const ht,
      hd.eventually_apply_implicitFunctionOfProdDomain hi] with x hx hx₁ hx₂
    exact hx (ψ x) hx₁ (hx₂.trans hz)
  have hder := (hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.hasDerivAt
  refine (hder.congr_of_eventuallyEq heq).congr_deriv ?_
  change -(A.inverse (d (1, 0))) = -b / a
  rw [neg_div, neg_inj, hi.inverse_apply_eq, hA, mul_div_cancel₀ _ ha]
  simp only [he, one_smul, mul_zero, add_zero]

#print axioms implicit_jet

end Karman.Wake
