import Karman.HighGap
import Karman.JointElim

namespace Karman.Wake
open MeasureTheory Filter

variable {E F G : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Eliminate the auxiliary variable in the stress bound for higher harmonics.
A nonzero test vector also forces the resulting upper bound to be nonnegative. -/
theorem high_joint {l : ℝ} {u : Jet ℝ} {z : ℂ} (hl : 0 < l) (hz : z.re = 0) (hi : 0 < z.im)
    (index : ∀ k : ℕ, 2 ≤ k →
      (∀ v, Shifted l u (k * z) v 0 → v.u =ᵐ[dx] 0) → Resolvent l u (k * z))
    (low : ∀ k : ℕ, 2 ≤ k → k < 12 → ∀ v, Shifted l u (k * z) v 0 → v.u =ᵐ[dx] 0)
    (δ γ top : ℝ) (V : Jet ℂ → E) (Λ : E →L[ℂ] F) (P : E →L[ℂ] G)
    (hd : 0 ≤ δ) (hV : ∀ v, Z v → V v = 0 → v.u =ᵐ[dx] 0)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (hn : ∃ x : F, x ≠ 0)
    (hc₀ : (8106479329266893/18014398509481984:ℝ) - γ - 1.014*(LC*0.0000002*31) - top >
      1.014*0.091)
    (hc : ∀ v, Z v → ∃ r : ℝ, r ≤ 1.014*(LC*0.0000002*31)*‖V v‖^2 ∧
      ((8106479329266893/18014398509481984:ℝ) - γ)*‖V v‖^2 ≤
        highForm l u z δ 12 v + ‖Λ (V v)‖^2 + r)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (X : D ≃ₗ[ℂ] D) (Y : F →ₗ[ℂ] D) (S : F →L[ℂ] F) (e : ℝ) (T : F → D → G)
    (hid : ∀ x y w, inner ℂ x (Λ w) = inner ℂ (T x y) (P w))
    (hj : ∀ x y, ‖T x y‖^2 ≤ ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2)
    (hs : ∀ x, 0 ≤ (inner ℂ x (((top-e : ℝ) • ContinuousLinearMap.id ℂ F - S) x)).re) :
    ∀ k : ℕ, 2 ≤ k → Resolvent l u (k * z) := by
  obtain ⟨A, hA⟩ := joint_elim X Y S 0 (fun x y => ‖T x y‖^2) top e hj (fun x _ => hs x)
  obtain ⟨x, hx⟩ := hn
  have htop : 0 ≤ top := by
    apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx) 2)
    rw [zero_mul]
    exact (sq_nonneg _).trans (hA x rfl)
  exact high_gap hl hz hi index low δ γ top V Λ P hd hV hP htop hc₀ hc
    (fun a => ⟨T a (A a), hid a (A a), hA a rfl⟩)

#print axioms high_joint

end Karman.Wake
