import Karman.StreamFollow

namespace Karman.Wake

/-- Apply the two functional bounds to the fixed and variable test vectors
in the pairing for the moving part of the pencil. -/
theorem move_pair {E G H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (W : E →L[ℂ] E) (U Z : E) (sw : ℕ → ℝ) (a b : ℝ)
    (data : ∃ (f : G →L[ℝ] ℂ) (g : H →L[ℝ] ℂ) (P : E → E → G) (Q : E → E → H),
      ‖f‖ ≤ a ∧ ‖g‖ ≤ b ∧ (∀ x y, inner ℂ y (W x) = (LC : ℂ)*(f (P x y)+g (Q x y))) ∧
      (‖P U Z‖ ≤ sw 2 ∧ ‖Q U Z‖ ≤ sw 8) ∧
      (∀ x, ‖P x Z‖ ≤ sw 1*‖x‖/0.186 ∧ ‖Q x Z‖ ≤ sw 7*‖x‖/0.186) ∧
      (∀ y, ‖P U y‖ ≤ sw 0*‖y‖ ∧ ‖Q U y‖ ≤ sw 6*‖y‖) ∧
      (∀ x y, ‖P x y‖ ≤ 92*‖x‖*‖y‖ ∧ ‖Q x y‖ ≤ ‖x‖*‖y‖/0.186)) :
    (∃ u v : ℂ, inner ℂ Z (W U) = (LC : ℂ)*(u+v) ∧
      ‖u‖ ≤ sw 2*a ∧ ‖v‖ ≤ sw 8*b) ∧
    (∀ x, ∃ u v : ℂ, inner ℂ Z (W x) = (LC : ℂ)*(u+v) ∧
      ‖u‖ ≤ sw 1*‖x‖/0.186*a ∧ ‖v‖ ≤ sw 7*‖x‖/0.186*b) ∧
    (∀ y, ∃ u v : ℂ, inner ℂ y (W U) = (LC : ℂ)*(u+v) ∧
      ‖u‖ ≤ sw 0*‖y‖*a ∧ ‖v‖ ≤ sw 6*‖y‖*b) ∧
    (∀ x y, ∃ u v : ℂ, inner ℂ y (W x) = (LC : ℂ)*(u+v) ∧
      ‖u‖ ≤ 92*‖x‖*‖y‖*a ∧ ‖v‖ ≤ ‖x‖*‖y‖/0.186*b) := by
  obtain ⟨f, g, P, Q, hf, hg, heq, hUZ, hZ, hU, hxy⟩ := data
  have pair (x y : E) {p q : ℝ} (h : ‖P x y‖ ≤ p ∧ ‖Q x y‖ ≤ q) :
      ∃ u v : ℂ, inner ℂ y (W x) = (LC : ℂ)*(u+v) ∧ ‖u‖ ≤ p*a ∧ ‖v‖ ≤ q*b := by
    refine ⟨f (P x y), g (Q x y), heq x y, ?_, ?_⟩
    · rw [mul_comm p a]
      exact f.le_of_opNorm_le_of_le hf h.1
    · rw [mul_comm q b]
      exact g.le_of_opNorm_le_of_le hg h.2
  exact ⟨pair U Z hUZ, fun x => pair x Z (hZ x), fun y => pair U y (hU y),
    fun x y => pair x y (hxy x y)⟩

#print axioms move_pair
end Karman.Wake
