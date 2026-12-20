import Karman.FirstDrift
import Karman.JointLift
import Karman.JointRot
import Karman.RotationJoin

namespace Karman.Wake
open scoped InnerProduct

-- The three coordinates are the stress, the weighted trial norm, and
-- the weighted mass. Keep the two binary64 weights exact as in LowTarget.
private theorem odd_cauchy {z x r t m u v b : ℝ} (hz : 0 < z)
    (hpair : z ≤ (r + u * t + v * m) * x)
    (hg : r^2 + t^2 + m^2 ≤ b * z) :
    z ≤ b * (1 + u^2 + v^2) * x^2 := by
  have hcs : (r + u * t + v * m)^2 ≤ (1 + u^2 + v^2) * (r^2 + t^2 + m^2) := by
    linarith only [sq_nonneg (t - u * r), sq_nonneg (m - v * r), sq_nonneg (u * m - v * t)]
  have hbound := hcs.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hsq := pow_le_pow_left₀ hz.le hpair 2
  rw [mul_pow] at hsq
  apply (mul_le_mul_iff_left₀ hz).mp
  linarith only [hsq, mul_le_mul_of_nonneg_right hbound (sq_nonneg x)]

private theorem odd_target {x y z r t m b p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hc : 0.2989 * x^2 ≤ 1.00006 * y * x + z^2)
    (hb : b < (0.2989 - 1.00006 * 0.046) /
      (1 + ((0.046 + 0.00271) / p)^2 + (0.0431 / q)^2))
    (hg : r^2 + (p * t)^2 + (q * m)^2 ≤ b * z^2)
    (hpair : z^2 ≤ r * x + (0.00271 * t + 0.0431 * m) * x + t * y) :
    0.046 * x ≤ y := by
  apply le_of_not_gt
  intro h
  have hx : 0 < x := by linarith only [hy, h]
  have hz : 0 < z^2 := by
    linarith only [hc, mul_lt_mul_of_pos_right h hx, sq_nonneg x]
  have hw : z^2 ≤ (r + (0.046 + 0.00271) / p * (p * t) + 0.0431 / q * (q * m)) * x := by
    rw [← mul_assoc _ p t, div_mul_cancel₀ _ hp.ne', ← mul_assoc _ q m, div_mul_cancel₀ _ hq.ne']
    linarith only [hpair, mul_le_mul_of_nonneg_left h.le ht]
  have hb' := (lt_div_iff₀ (by positivity)).mp hb
  have hupper := (odd_cauchy hz hw hg).trans_lt (mul_lt_mul_of_pos_right hb' (sq_pos_of_pos hx))
  linarith only [hc, hupper, mul_lt_mul_of_pos_right h hx]

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- On the odd stream the stress bound applies to every moment vector.
The adjoint lower bound and the index implication exclude a primal kernel. -/
theorem odd_joint
    (L A : E →L[ℂ] E) (Λ : E →L[ℂ] F) (P : E →L[ℂ] G)
    (g m : E → ℝ) (d : ℂ)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (hg : ∀ v, g v ≤ ‖v‖) (hm : ∀ v, m v ≤ ‖v‖ / 0.186)
    (hg0 : ∀ v, 0 ≤ g v) (hm0 : ∀ v, 0 ≤ m v)
    (δ γ b : ℝ) (hd : d = 1 - (δ : ℂ) * Complex.I)
    (hδ : 1 + δ^2 < (1.00006 : ℝ)^2)
    (hc : (5404319552844595 / 18014398509481984 : ℝ) - γ -
      1.00006 * (LC * 0.00000048 * 92) > 0.2989)
    (htop : b < (0.2989 - 1.00006 * 0.046) /
      (1 + ((0.046 + 0.00271) / (3602879701896397 / 18014398509481984))^2 +
        (0.0431 / (5404319552844595 / 36028797018963968))^2))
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
    (hs : ∀ x, 0 ≤ (inner ℂ x (((b-e : ℝ) • ContinuousLinearMap.id ℂ F - S) x)).re) :
    ∀ x, L x = 0 → x = 0 := by
  have hLC : 0 < LC := by
    rw [LC, Rat.cast_pos]
    decide +kernel
  obtain ⟨hne, hnorm, hcoer⟩ := joint_rot L Λ d δ γ 0.2989 1.00006
    (LC * 0.00000048 * 92) (5404319552844595 / 18014398509481984) hd
    (by norm_num) hδ (by positivity) hc hrot
  have hdiff := first_drift (L - A) g m hg hm hg0 hm0 hΔ
  have hadj (w : E) : 0.046 * ‖w‖ ≤ ‖(L†) w‖ := by
    obtain ⟨u, t, he, ht⟩ := joint_all A Λ P m X Z S b e _ _ v T hid hj hs b le_rfl (Λ w)
    refine odd_target ?_ ?_ (norm_nonneg _) (norm_nonneg _)
      (rotation_norm L Λ hnorm hcoer w) htop ht ?_
    · positivity
    · positivity
    have hpair : inner ℂ (Λ w) (Λ w) =
        inner ℂ t (P w) - inner ℂ ((L - A) u) w + inner ℂ u ((L†) w) := by
      rw [← he w, ContinuousLinearMap.sub_apply, inner_sub_left, L.adjoint_inner_right,
        sub_sub_sub_cancel_right, sub_add_cancel]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_re_eq_norm, hpair]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hP w) (norm_nonneg t)))
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hdiff u) (norm_nonneg w)))))
      (norm_inner_le_norm _ _))
  have hinj : Function.Injective (L†) := by
    intro w u h
    have hw := hadj (w - u)
    rw [map_sub, h, sub_self, norm_zero] at hw
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hw]))
  have hi := (rotation_index L Λ hne (by norm_num) hcoer).2 0 isCompactOperator_zero
  rw [add_zero] at hi
  intro x hx
  obtain ⟨w, hw⟩ := hi hinj x
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  calc
    inner ℂ x x = inner ℂ x ((L†) w) := by rw [hw]
    _ = 0 := by rw [L.adjoint_inner_right, hx, inner_zero_left]

#print axioms odd_joint

end Karman.Wake
