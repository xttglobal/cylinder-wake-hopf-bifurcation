import Karman.StressFirst
import Karman.JointRot
import Karman.JointLift
import Karman.FirstCost

namespace Karman.Wake

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Absorb the error in the rotated form and eliminate the auxiliary variable
in the joint stress bound to obtain the first harmonic test. -/
theorem first_joint
    (L A : E →L[ℂ] E) (Λ : E →L[ℂ] F) (f : F →L[ℂ] ℂ) (P : E →L[ℂ] G)
    (g m : E → ℝ) (d : ℂ)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (hg : ∀ v, g v ≤ ‖v‖) (hm : ∀ v, m v ≤ ‖v‖ / 0.186)
    (hg0 : ∀ v, 0 ≤ g v) (hm0 : ∀ v, 0 ≤ m v)
    (δ γ b : ℝ) (hd : d = 1 - (δ : ℂ) * Complex.I)
    (hb : b < 0.160590) (hγ : γ < 0.000010) (hδ : 1 + δ^2 < (1.00006 : ℝ)^2)
    (hc : (5404319552844595 / 18014398509481984 : ℝ) - 0.000010 -
      1.00006 * (LC * 0.00000048 * 92) > 0.2989)
    (hrot : ∀ w, ∃ z : ℂ, ‖z‖ ≤ LC * 0.00000048 * 92 * ‖w‖^2 ∧
      ((5404319552844595 / 18014398509481984 : ℝ) - γ) * ‖w‖^2 ≤
        (d * (inner ℂ w (L w) + z)).re + ‖Λ w‖^2)
    (hΔ : ∀ x y, ‖inner ℂ y ((L - A) x)‖ ≤
      0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
      (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (X : D ≃ₗ[ℂ] D) (Z : F →ₗ[ℂ] D) (S : F →L[ℂ] F) (e : ℝ)
    (v : F → D → E) (T : F → D → G)
    (hid : ∀ x y w, inner ℂ x (Λ w) - inner ℂ (A (v x y)) w = inner ℂ (T x y) (P w))
    (hj : ∀ x y, ‖T x y‖^2 + ((3602879701896397 / 18014398509481984 : ℝ) * ‖v x y‖)^2 +
      ((5404319552844595 / 36028797018963968 : ℝ) * m (v x y))^2 ≤
      ‖X y + Z x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2)
    (hs : ∀ x, f x = 0 → 0 ≤ (inner ℂ x (((b-e : ℝ) • ContinuousLinearMap.id ℂ F - S) x)).re) :
    (∀ x y : E, (∀ p q : ℂ, ‖L (p • x + q • y)‖ ≤ 0.090 * ‖p • x + q • y‖) →
      ¬ LinearIndependent ℂ ![x, y]) ∧
    (∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (L + K) → Function.Surjective (L + K)) := by
  have hLC : 0 < LC := by
    rw [LC, Rat.cast_pos]
    decide +kernel
  obtain ⟨hne, hnorm, hcoercive⟩ := joint_rot L Λ d δ γ 0.2989 1.00006
    (LC * 0.00000048 * 92) (5404319552844595 / 18014398509481984) hd
    (by norm_num) hδ (mul_nonneg (mul_nonneg hLC.le (by norm_num)) (by norm_num))
    (lt_trans hc (sub_lt_sub_right (sub_lt_sub_left hγ _) _)) hrot
  refine stress_first L A Λ f P g m d hP hg hm hg0 hm0 hne hnorm hcoercive hΔ ?_
  intro x hx
  obtain ⟨u, t, he, ht⟩ := joint_lift A Λ P m f X Z S b e _ _ v T hid hj hs 0.160590 hb.le x hx
  exact ⟨u, t, he, first_cost ht⟩

#print axioms first_joint

end Karman.Wake
