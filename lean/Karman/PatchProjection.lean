import Karman.StreamOnto

namespace Karman.Wake

/-- The distances from the trial vectors to the patch centers, enlarged by
the residuals divided by the projected gap, enclose the normalized null pair. -/
theorem patch_projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (u z : E) (hun : ‖u‖ = 1) (hzn : ‖z‖ = 1)
    (hu : ‖L u‖ ≤ 0.0128) (hz : ‖ContinuousLinearMap.adjoint L z‖ ≤ 0.0054)
    (hg : ∀ x y : E, (∀ a b : ℂ, ‖L (a • x + b • y)‖ ≤ 0.090 * ‖a • x + b • y‖) →
      ¬ LinearIndependent ℂ ![x, y])
    (hi : ∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (L + K) → Function.Surjective (L + K))
    (v w P Q U Z : E) {a b : ℝ}
    (hv : L v = 0) (hw : ∀ x, inner ℂ w (L x) = 0)
    (hp : inner ℂ u (U - v) = 0) (hq : inner ℂ z (Z - w) = 0)
    (ha : ‖U - P‖ + ‖L U‖ / 0.088 ≤ a)
    (hb : ‖Z - Q‖ + ‖ContinuousLinearMap.adjoint L Z‖ / 0.088 ≤ b) :
    ‖v - P‖ ≤ a ∧ ‖w - Q‖ ≤ b := by
  have honto := (stream_onto L u z hun hzn hu hz hg hi).1
  obtain ⟨f, hf⟩ := moment_gap L 0.090 (by norm_num) hg
  have hplane (x : E) (hux : inner ℂ u x = 0) (hx : ‖x‖ = 1) :=
    plane_vector L f 0.090 hf u x hun hx hux
  obtain ⟨hU, hZ⟩ := projected_price L u z U Z v w hzn honto
    (schur_complement L u z hzn hu hz hplane) hp ⟨0, by rw [hv, zero_smul]⟩ hq (fun x _ => hw x)
  have bound (x X Y : E) {r d : ℝ} (hx : 0.088 * ‖X - x‖ ≤ r)
      (hd : ‖X - Y‖ + r / 0.088 ≤ d) : ‖x - Y‖ ≤ d := by
    have hdiv : ‖X - x‖ ≤ r / 0.088 := by
      rw [le_div_iff₀ (by norm_num : (0.088 : ℝ) > 0), mul_comm]
      exact hx
    refine (norm_sub_le_norm_sub_add_norm_sub x X Y).trans ?_
    rw [norm_sub_rev x X, add_comm]
    exact (add_le_add le_rfl hdiv).trans hd
  exact ⟨bound v U P hU ha, bound w Z Q hZ hb⟩

#print axioms patch_projection

end Karman.Wake
