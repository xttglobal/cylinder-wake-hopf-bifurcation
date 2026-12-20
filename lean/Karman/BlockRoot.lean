import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! Simplicity of a root of the operator pencil after scalar block elimination. -/

namespace Karman.Wake

open scoped Topology

/-- Subtract the multiple of the root vector with matching projection.
The left null functional rules out a second vector in the root chain. -/
theorem block_root {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L M : E →L[ℂ] E) (p : E) (z : E →L[ℂ] ℂ)
    (α : E →L[ℂ] ℂ) (ha : α p ≠ 0) (hp : L p = 0)
    (hc : ∀ x, α x = 0 → L x = 0 → x = 0)
    (hz : ∀ x, z (L x) = 0) (hd : z (M p) ≠ 0) :
    p ≠ 0 ∧ (∀ x, L x = 0 → ∃ c : ℂ, x = c • p) ∧ ¬ ∃ x, L x = M p := by
  refine ⟨fun h => ha (by rw [h, map_zero]), ?_, ?_⟩
  · intro x hx
    refine ⟨α x / α p, sub_eq_zero.mp (hc _ ?_ ?_)⟩
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ha, sub_self]
    · rw [map_sub, map_smul, hx, hp, smul_zero, sub_self]
  · rintro ⟨x, hx⟩
    exact hd (hx ▸ hz x)

/-- Differentiate the corrected trial vector after applying the pencil. -/
theorem pencil_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L M : E →L[ℂ] E) (p : ℂ → E) (hp : DifferentiableAt ℂ p 0) :
    HasDerivAt (fun t => L (p t) + t • M (p t)) (L (deriv p 0) + M (p 0)) 0 := by
  have hL := L.hasFDerivAt.comp_hasDerivAt 0 hp.hasDerivAt
  have hM := M.hasFDerivAt.comp_hasDerivAt 0 hp.hasDerivAt
  simpa only [Function.comp_apply, zero_smul, one_smul, zero_add] using
    hL.fun_add ((hasDerivAt_id' (0 : ℂ)).fun_smul hM)

/-- The correction's derivative disappears on pairing with a left null functional. -/
theorem scalar_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L M : E →L[ℂ] E) (p : ℂ → E) (z : E →L[ℂ] ℂ)
    (hp : DifferentiableAt ℂ p 0) (hz : ∀ x, z (L x) = 0) :
    HasDerivAt (fun t => z (L (p t) + t • M (p t))) (z (M (p 0))) 0 := by
  apply (z.hasFDerivAt.comp_hasDerivAt 0 (pencil_deriv L M p hp)).congr_deriv
  rw [map_add, hz, zero_add]

/-- At a root, differentiating the moving test contributes zero as well. -/
theorem scalar_deriv_moving {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L M : E →L[ℂ] E) (p : ℂ → E) (z : ℂ → E →L[ℂ] ℂ)
    (hp : DifferentiableAt ℂ p 0) (hzd : DifferentiableAt ℂ z 0)
    (hL : L (p 0) = 0) (hz : ∀ x, z 0 (L x) = 0) :
    HasDerivAt (fun t => z t (L (p t) + t • M (p t))) (z 0 (M (p 0))) 0 := by
  apply (hzd.hasDerivAt.clm_apply (pencil_deriv L M p hp)).congr_deriv
  rw [hL, zero_smul, zero_add, map_zero, zero_add, map_add, hz, zero_add]

/-- After eliminating the complementary block, the residual lies on a line
detected by the test. At a zero the test then annihilates the whole range,
and a nonzero scalar derivative excludes a second vector in the chain. -/
theorem block_root_of_simple_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L M : E →L[ℂ] E) (p : ℂ → E) (z : ℂ → E →L[ℂ] ℂ)
    (α : E →L[ℂ] ℂ) (ha : α (p 0) ≠ 0)
    (hc : ∀ x, α x = 0 → L x = 0 → x = 0)
    (hp : DifferentiableAt ℂ p 0) (hzd : DifferentiableAt ℂ z 0)
    (hzc : ∀ x, α x = 0 → z 0 (L x) = 0)
    (q : E) (hq : z 0 q ≠ 0) (hline : ∃ c : ℂ, L (p 0) = c • q)
    (j : ℂ → ℂ) (hj : j =ᶠ[𝓝 0] fun t => z t (L (p t) + t • M (p t)))
    (hj₀ : j 0 = 0) (hd : deriv j 0 ≠ 0) :
    p 0 ≠ 0 ∧ (∀ x, L x = 0 → ∃ c : ℂ, x = c • p 0) ∧ ¬ ∃ x, L x = M (p 0) := by
  obtain ⟨c, he⟩ := hline
  have hzero := hj.eq_of_nhds.symm.trans hj₀
  rw [zero_smul, add_zero, he, map_smul, smul_eq_mul] at hzero
  have hL : L (p 0) = 0 := by
    rw [he, (mul_eq_zero.mp hzero).resolve_right hq, zero_smul]
  have hz : ∀ x, z 0 (L x) = 0 := by
    intro x
    have hx := hzc (x - (α x / α (p 0)) • p 0) (by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ha, sub_self])
    rwa [map_sub, map_smul, hL, smul_zero, sub_zero] at hx
  apply block_root L M (p 0) (z 0) α ha hL hc hz
  rw [← ((scalar_deriv_moving L M p z hp hzd hL hz).congr_of_eventuallyEq hj).deriv]
  exact hd

#print axioms block_root
#print axioms pencil_deriv
#print axioms scalar_deriv
#print axioms scalar_deriv_moving
#print axioms block_root_of_simple_zero

end Karman.Wake
