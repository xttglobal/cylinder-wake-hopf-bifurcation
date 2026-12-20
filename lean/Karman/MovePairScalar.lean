import Karman.MovePair

/-!
# `move_pair` data in the scalar design

If the moving block splits as W = LC·(W₁ + W₂) (in the application W₁ = 𝒯(g′1_D), W₂ = 𝒯(g′1_O)) and the two
pairings satisfy the bounds of `move_pair` scaled by a and b, then `move_pair`'s data holds with G = H = ℂ,
f = a·id, g = b·id, P x y = ⟨y, W₁x⟩/a, Q x y = ⟨y, W₂x⟩/b. Design: `notes/lean/move-pair-spec.md`.
-/

namespace Karman.Wake

theorem move_pair_scalar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W W₁ W₂ : E →L[ℂ] E) (hW : ∀ x, W x = (LC : ℂ) • (W₁ x + W₂ x)) (U Z : E) (sw : ℕ → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hUZ : ‖inner ℂ Z (W₁ U)‖ ≤ sw 2 * a ∧ ‖inner ℂ Z (W₂ U)‖ ≤ sw 8 * b)
    (hZ : ∀ x, ‖inner ℂ Z (W₁ x)‖ ≤ sw 1 * ‖x‖ / 0.186 * a ∧ ‖inner ℂ Z (W₂ x)‖ ≤ sw 7 * ‖x‖ / 0.186 * b)
    (hU : ∀ y, ‖inner ℂ y (W₁ U)‖ ≤ sw 0 * ‖y‖ * a ∧ ‖inner ℂ y (W₂ U)‖ ≤ sw 6 * ‖y‖ * b)
    (hxy : ∀ x y, ‖inner ℂ y (W₁ x)‖ ≤ 92 * ‖x‖ * ‖y‖ * a ∧ ‖inner ℂ y (W₂ x)‖ ≤ ‖x‖ * ‖y‖ / 0.186 * b) :
    ∃ (f : ℂ →L[ℝ] ℂ) (g : ℂ →L[ℝ] ℂ) (P : E → E → ℂ) (Q : E → E → ℂ),
      ‖f‖ ≤ a ∧ ‖g‖ ≤ b ∧ (∀ x y, inner ℂ y (W x) = (LC : ℂ)*(f (P x y)+g (Q x y))) ∧
      (‖P U Z‖ ≤ sw 2 ∧ ‖Q U Z‖ ≤ sw 8) ∧
      (∀ x, ‖P x Z‖ ≤ sw 1*‖x‖/0.186 ∧ ‖Q x Z‖ ≤ sw 7*‖x‖/0.186) ∧
      (∀ y, ‖P U y‖ ≤ sw 0*‖y‖ ∧ ‖Q U y‖ ≤ sw 6*‖y‖) ∧
      (∀ x y, ‖P x y‖ ≤ 92*‖x‖*‖y‖ ∧ ‖Q x y‖ ≤ ‖x‖*‖y‖/0.186) := by
  have hn : ∀ c : ℝ, 0 ≤ c → ‖c • ContinuousLinearMap.id ℝ ℂ‖ ≤ c := fun c hc => by
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_of_le_one_right hc ContinuousLinearMap.norm_id_le
  have hdiv : ∀ {w : ℂ} {c r : ℝ}, 0 < c → ‖w‖ ≤ r * c → ‖w / (c : ℂ)‖ ≤ r := fun hc h => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_le_iff₀ hc]
    exact h
  refine ⟨a • ContinuousLinearMap.id ℝ ℂ, b • ContinuousLinearMap.id ℝ ℂ,
    fun x y => inner ℂ y (W₁ x) / (a : ℂ), fun x y => inner ℂ y (W₂ x) / (b : ℂ),
    hn a ha.le, hn b hb.le, fun x y => ?_, ⟨hdiv ha hUZ.1, hdiv hb hUZ.2⟩,
    fun x => ⟨hdiv ha (hZ x).1, hdiv hb (hZ x).2⟩, fun y => ⟨hdiv ha (hU y).1, hdiv hb (hU y).2⟩,
    fun x y => ⟨hdiv ha (hxy x y).1, hdiv hb (hxy x y).2⟩⟩
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  simp only [smul_apply, ContinuousLinearMap.id_apply, Complex.real_smul]
  rw [hW, inner_smul_right, inner_add_right]
  field_simp

#print axioms move_pair_scalar

end Karman.Wake
