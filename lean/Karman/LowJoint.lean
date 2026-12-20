import Karman.LowStress
import Karman.JointRot
import Karman.JointLift

namespace Karman.Wake

variable {E F G : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The rotated diagonal estimate and the reduced joint bound imply the
low-mode lower bound and bijectivity, with the stress weights of `low_stress`. -/
theorem low_joint
    (L A : E →L[ℂ] E) (Λ : E →L[ℂ] F) (P : E →L[ℂ] G)
    (g m : E → ℝ) (d : ℂ) {l r s : ℝ} {k : ℕ} (hl : l ∈ J) (hk : 2 ≤ k)
    (hr : 0.1868 * k ≤ r) (hs : |s| ≤ 0.002511 * k)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (hg : ∀ v, g v ≤ ‖v‖) (hm : ∀ v, m v ≤ ‖v‖ / r)
    (hg0 : ∀ v, 0 ≤ g v) (hm0 : ∀ v, 0 ≤ m v)
    (δ γ : ℝ) (hd : d = 1 - (δ : ℂ) * Complex.I) (hδ : 1 + δ^2 < (1.0018 : ℝ)^2)
    (hc : (5404319552844595 / 18014398509481984 : ℝ) - γ -
      1.0018 * (LC * 0.0000002 * 64.75) > 0.29969)
    (hrot : ∀ w, ∃ z : ℂ, ‖z‖ ≤ LC * 0.0000002 * 64.75 * ‖w‖^2 ∧
      ((5404319552844595 / 18014398509481984 : ℝ) - γ) * ‖w‖^2 ≤
        (d * (inner ℂ w (L w) + z)).re + ‖Λ w‖^2)
    (hΔ : ∀ x y, ‖inner ℂ y ((L - A) x)‖ ≤
      |l - LC| / l * g x * g y + LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ +
      (0.32 * |l - LC| + LC * 0.000002) * m x * g y + |s| * m x * m y)
    (b σ : ℝ) (hσ : 0.0733 ≤ σ)
    (htop : b < (0.29969 - 1.0018 * σ) /
      (1 + ((σ + 0.00138) / (3602879701896397 / 18014398509481984))^2 +
        (0.0215 / (5404319552844595 / 36028797018963968))^2))
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (X : D ≃ₗ[ℂ] D) (Z : F →ₗ[ℂ] D) (S : F →L[ℂ] F) (e : ℝ)
    (v : F → D → E) (T : F → D → G)
    (hid : ∀ x y w, inner ℂ x (Λ w) - inner ℂ (A (v x y)) w = inner ℂ (T x y) (P w))
    (hj : ∀ x y, ‖T x y‖^2 + ((3602879701896397 / 18014398509481984 : ℝ) * ‖v x y‖)^2 +
      ((5404319552844595 / 36028797018963968 : ℝ) * m (v x y))^2 ≤
      ‖X y + Z x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2)
    (hs' : ∀ x, 0 ≤ (inner ℂ x (((b-e : ℝ) • ContinuousLinearMap.id ℂ F - S) x)).re) :
    (∀ v, 0.0733 * ‖v‖ ≤ ‖L v‖) ∧ Function.Bijective L := by
  have hLC : 0 < LC := by
    simp only [LC, Rat.cast_pos]
    decide +kernel
  obtain ⟨hd0, hb, hcoer⟩ := joint_rot L Λ d δ γ 0.29969 1.0018 (LC * 0.0000002 * 64.75)
    (5404319552844595 / 18014398509481984) hd (by norm_num) hδ (by positivity) hc hrot
  have lower := low_stress L A Λ P g m d hl hk hr hs hP hg hm hg0 hm0 hd0 hb hcoer hΔ b σ hσ htop
    (joint_all A Λ P m X Z S b e _ _ v T hid hj hs' b le_rfl)
  have hinj : Function.Injective L := by
    intro x y h
    have hxy := lower (x - y)
    rw [map_sub, h, sub_self, norm_zero] at hxy
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hxy (by norm_num)))
  have index : Function.Injective L → Function.Surjective L := by
    simpa only [add_zero] using (rotation_index L Λ hd0 (by norm_num) hcoer).1 0 isCompactOperator_zero
  exact ⟨lower, hinj, index hinj⟩

#print axioms low_joint

end Karman.Wake
