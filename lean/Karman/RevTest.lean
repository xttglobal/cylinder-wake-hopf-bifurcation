import Karman.Statement

namespace Karman.Wake
open MeasureTheory Filter

/-- Separating tests recover the operator equation from the weak periodic equation. -/
theorem rev_test {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q l w w₀ : ℝ} {u : Jet ℝ} {a : Oscillation}
    (T B : X →L[ℝ] F) (N : X →L[ℝ] X →L[ℝ] F) (x : X)
    (P : ℝ → Field ℝ → F →ₗ[ℝ] ℝ)
    (hs : ∀ v, (∀ᵐ t ∂dτ, ∀ φ, Test φ → P t φ v = 0) → v = 0)
    (ht : ∀ᵐ t ∂dτ, ∀ φ : Field ℝ, Test φ →
      let v := perturb a t
      let R := fun y k => w * a.dt t y k - lin l u v y k + l * conv v.u v y k
      (∫ y, (R y 0 * φ y 0 + R y 1 * φ y 1) ∂dx) =
        P t φ (T x) + (w - w₀) * P t φ (B x) + l * P t φ (N x x))
    (h : Periodic q l w u a) : T x + (w - w₀) • B x + l • N x x = 0 := by
  apply hs
  filter_upwards [ht, h.2.2.2.2] with t hpair hzero
  intro φ hφ
  simp only [map_add, map_smul, smul_eq_mul]
  exact (hpair φ hφ).symm.trans (hzero φ hφ)

#print axioms rev_test

end Karman.Wake
