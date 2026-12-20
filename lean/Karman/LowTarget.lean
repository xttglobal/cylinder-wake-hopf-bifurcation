import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! Lower bound for the perturbed pencil with the exact weights and
target comparison of inverse.py:114–116. -/

namespace Karman.Wake
open scoped InnerProduct

private theorem target_cauchy {z x r t m u v b : ℝ} (hz : 0 < z)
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

private theorem low_target_arith {x y z r t m b s p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hc : 0.29969 * x^2 ≤ 1.0018 * y * x + z^2)
    (hs : 0.0733 ≤ s)
    (hb : b < (0.29969 - 1.0018 * s) / (1 + ((s + 0.00138) / p)^2 + (0.0215 / q)^2))
    (hg : r^2 + (p * t)^2 + (q * m)^2 ≤ b * z^2)
    (hpair : z^2 ≤ r * x + (0.00138 * t + 0.0215 * m) * x + t * y) :
    0.0733 * x ≤ y := by
  apply le_of_not_gt
  intro h
  have hx : 0 < x := by linarith only [hy, h]
  have hz : 0 < z^2 := by
    linarith only [hc, mul_lt_mul_of_pos_right h hx, sq_nonneg x]
  have hys := h.trans_le (mul_le_mul_of_nonneg_right hs hx.le)
  have hw : z^2 ≤ (r + (s + 0.00138) / p * (p * t) + 0.0215 / q * (q * m)) * x := by
    rw [← mul_assoc _ p t, div_mul_cancel₀ _ hp.ne', ← mul_assoc _ q m, div_mul_cancel₀ _ hq.ne']
    linarith only [hpair, mul_le_mul_of_nonneg_left hys.le ht]
  have hb' := (lt_div_iff₀ (by positivity)).mp hb
  have hupper := (target_cauchy hz hw hg).trans_lt (mul_lt_mul_of_pos_right hb' (sq_pos_of_pos hx))
  linarith only [hc, hupper, mul_lt_mul_of_pos_right hys hx]

/-- The rotation exponent of the verified low-harmonic test for 2 ≤ k < 12,
`../karman/rigour/certificates/oscillation/proof/rotate.py:110–111` at fb00dd7:
.0733 at k = 2, .20 at k = 3, .18 at k = 4 and .151 for 5 ≤ k ≤ 11. -/
def lowSigma (k : ℕ) : ℝ :=
  if k = 2 then 0.0733 else if k = 3 then 0.20 else if k = 4 then 0.18 else 0.151

theorem lowSigma_ge (k : ℕ) : 0.0733 ≤ lowSigma k := by
  unfold lowSigma
  split_ifs <;> norm_num

/-- The Gram estimate with binary64 weights and a target at least 0.0733
gives the desired lower bound, via the adjoint and the index implication. -/
theorem low_target {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (L A : E →L[ℂ] E) (Λ : E →L[ℂ] F)
    (mass : E → ℝ) (hm : ∀ v, 0 ≤ mass v)
    (hi : Function.Injective (L†) → Function.Surjective (L†))
    (hc : ∀ w, 0.29969 * ‖w‖^2 ≤ 1.0018 * ‖(L†) w‖ * ‖w‖ + ‖Λ w‖^2)
    (hd : ∀ v, ‖(L - A) v‖ ≤ 0.00138 * ‖v‖ + 0.0215 * mass v)
    (b : ℝ) (s : ℝ) (hs : 0.0733 ≤ s)
    (hb : b < (0.29969 - 1.0018 * s) /
      (1 + ((s + 0.00138) / (3602879701896397 / 18014398509481984))^2 +
        (0.0215 / (5404319552844595 / 36028797018963968))^2))
    (hg : ∀ x, ∃ v, ‖(Λ†) x - A v‖^2 +
      ((3602879701896397 / 18014398509481984 : ℝ) * ‖v‖)^2 +
      ((5404319552844595 / 36028797018963968 : ℝ) * mass v)^2 ≤ b * ‖x‖^2) :
    ∀ x, 0.0733 * ‖x‖ ≤ ‖L x‖ := by
  have hadj (w : E) : 0.0733 * ‖w‖ ≤ ‖(L†) w‖ := by
    obtain ⟨v, hv⟩ := hg (Λ w)
    refine low_target_arith ?_ ?_ (norm_nonneg _) (norm_nonneg _) (hc w) hs hb hv ?_
    · positivity
    · positivity
    have he : inner ℂ (Λ w) (Λ w) =
        inner ℂ ((Λ†) (Λ w) - A v) w - inner ℂ ((L - A) v) w + inner ℂ v ((L†) w) := by
      rw [ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_left,
        Λ.adjoint_inner_left, L.adjoint_inner_right, sub_sub_sub_cancel_right, sub_add_cancel]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_re_eq_norm, he]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hd v) (norm_nonneg w)))))
      (norm_inner_le_norm _ _))
  have hinj : Function.Injective (L†) := by
    intro w v h
    have hw := hadj (w - v)
    rw [map_sub, h, sub_self, norm_zero] at hw
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hw]))
  intro x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨w, hw⟩ := hi hinj x
  have h := hadj w
  rw [hw] at h
  have hp := norm_inner_le_norm (𝕜 := ℂ) (L x) w
  rw [← L.adjoint_inner_right, hw, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at hp
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp
  linarith only [hp, mul_le_mul_of_nonneg_left h (norm_nonneg (L x))]

#print axioms low_target

end Karman.Wake
