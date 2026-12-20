import Karman.CorrectedAt
import Karman.MomentGap

namespace Karman.Wake

/-- The plane gap and compact perturbation index condition give unique
solutions of the projected stream equation and its adjoint. -/
theorem stream_onto {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (u z : E) (hun : ‖u‖ = 1) (hzn : ‖z‖ = 1)
    (hu : ‖L u‖ ≤ 0.0128) (hz : ‖ContinuousLinearMap.adjoint L z‖ ≤ 0.0054)
    (hg : ∀ x y : E, (∀ p q : ℂ, ‖L (p • x + q • y)‖ ≤ 0.090 * ‖p • x + q • y‖) →
      ¬ LinearIndependent ℂ ![x, y])
    (hi : ∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (L + K) → Function.Surjective (L + K)) :
    (∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧ L x - inner ℂ z (L x) • z = y) ∧
    (∀ y, inner ℂ u y = 0 → ∃! x, inner ℂ z x = 0 ∧
      L.adjoint x - inner ℂ u (L.adjoint x) • u = y) := by
  obtain ⟨f, hf⟩ := moment_gap L 0.090 (by norm_num) hg
  have hplane (v : E) (huv : inner ℂ u v = 0) (hv : ‖v‖ = 1) :=
    plane_vector L f 0.090 hf u v hun hv huv
  have hinj := (schur_ortho L u z hzn hu hz hplane).2
  have honto := ortho_onto L u z hun hzn hinj hi
  exact ⟨honto, dual_onto L u z hun hzn honto⟩

#print axioms stream_onto

end Karman.Wake
