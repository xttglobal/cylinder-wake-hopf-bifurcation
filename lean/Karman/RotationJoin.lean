import Karman.GramFirst
import Karman.AdjointPlane
import Karman.RotationCoercive
import Karman.RotationFredholm
import Karman.RotationTest

/-! The finite moment term repairs both rotated operators. The three-term
Gram test then rules out a second small direction without a polar decomposition. -/
namespace Karman.Wake
open scoped InnerProduct ComplexConjugate

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [FiniteDimensional ℂ F]

theorem rotation_index (L : E →L[ℂ] E) (Λ : E →L[ℂ] F) {d : ℂ} {c : ℝ}
    (hd : d ≠ 0) (hc : 0 < c)
    (h : ∀ x, c * ‖x‖^2 ≤ (d * inner ℂ x (L x)).re + ‖Λ x‖^2) :
    (∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (L + K) → Function.Surjective (L + K)) ∧
    (∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (L† + K) → Function.Surjective (L† + K)) :=
  ⟨rotation_fredholm L Λ hd (rotation_coercive L Λ hc h),
   rotation_fredholm (L†) Λ (d := conj d) (by simpa using hd)
     (rotation_coercive (L†) Λ hc (rotation_dual L Λ h))⟩

theorem rotation_first (L A : E →L[ℂ] E) (Λ : E →L[ℂ] F) (f : F →L[ℂ] ℂ)
    (mass : E → ℝ) (hm : ∀ v, 0 ≤ mass v)
    (d : ℂ) (hd : d ≠ 0) (hb : ‖d‖ ≤ 1.00006)
    (hc : ∀ w, 0.2989 * ‖w‖^2 ≤ (d * inner ℂ w (L w)).re + ‖Λ w‖^2)
    (hΔ : ∀ v, ‖(L - A) v‖ ≤ 0.00271 * ‖v‖ + 0.0431 * mass v)
    (hg : ∀ x, f x = 0 → ∃ v, ‖(Λ†) x - A v‖^2 + (0.2 * ‖v‖)^2 +
        (0.15 * mass v)^2 ≤ 0.160591 * ‖x‖^2) :
    (∀ x y : E, (∀ p q : ℂ, ‖L (p • x + q • y)‖ ≤ 0.090 * ‖p • x + q • y‖) →
      ¬ LinearIndependent ℂ ![x, y]) ∧
    (∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (L + K) → Function.Surjective (L + K)) := by
  obtain ⟨hi, ha⟩ := rotation_index L Λ hd (by norm_num) hc
  exact ⟨adjoint_plane L (c := 0.090) (by norm_num) ha (gram_first L A Λ f mass hm
    (rotation_norm L Λ hb hc) hΔ hg), hi⟩

#print axioms rotation_index
#print axioms rotation_first
end Karman.Wake
