import Karman.JetImplicit
import Karman.FrozenRoot

/-! Differentiating a root selected by local uniqueness in a product neighborhood. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- For a real or complex parameter, the implicit branch stays near the given
interior zero. Local uniqueness along this branch suffices to differentiate
the selection, even when its continuity is unknown. -/
theorem local_implicit {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {j : 𝕜 → ℂ → ℂ} {t : 𝕜 → ℂ} {l : 𝕜} {a b : ℂ}
    (ha : a ≠ 0) (ht : ‖t l‖ < 1) (hz : j l (t l) = 0)
    (hu : ∀ᶠ p in 𝓝 (l, t l), ‖p.2‖ < 1 → j p.1 p.2 = 0 → t p.1 = p.2)
    (d : (𝕜 × ℂ) →L[𝕜] ℂ) (hd : HasStrictFDerivAt (Function.uncurry j) d (l, t l))
    (he : ∀ x, d x = x.1 • b + a * x.2) :
    HasDerivAt t (-b / a) l := by
  let A := d ∘L ContinuousLinearMap.inr 𝕜 𝕜 ℂ
  have hA (z : ℂ) : A z = a * z := by
    change d (0, z) = _
    simp only [he, zero_smul, zero_add]
  have hi : A.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.mul 𝕜 ℂ a⁻¹)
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
  have hp : Tendsto (fun x => (x, ψ x)) (𝓝 l) (𝓝 (l, t l)) :=
    tendsto_id.prodMk_nhds hψ
  have heq : t =ᶠ[𝓝 l] ψ := by
    filter_upwards [hp.eventually hu, hψ.norm.eventually_lt_const ht,
      hd.eventually_apply_implicitFunctionOfProdDomain hi] with x hx hx₁ hx₂
    exact hx hx₁ (hx₂.trans hz)
  have hder := (hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.hasDerivAt
  refine (hder.congr_of_eventuallyEq heq).congr_deriv ?_
  change -(A.inverse (d (1, 0))) = -b / a
  rw [neg_div, neg_inj, hi.inverse_apply_eq, hA, mul_div_cancel₀ _ ha]
  simp only [he, one_smul, mul_zero, add_zero]

#print axioms local_implicit

end Karman.Wake
