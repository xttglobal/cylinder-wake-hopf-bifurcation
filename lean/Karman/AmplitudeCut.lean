import Karman.Statement

/-! Shrinking Galdi's local uniqueness neighborhood after phase normalization. -/

open MeasureTheory Set

namespace Karman.Wake

theorem Xnorm_nonneg (q : ℝ) (v : Jet ℝ) : 0 ≤ Xnorm q v := by
  unfold Xnorm
  apply List.sum_nonneg
  intro z hz
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
  unfold lpNorm
  split
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem Ynorm_le_size (q w f : ℝ) (u : Oscillation) : Ynorm u ≤ size q w f u := by
  calc
    Ynorm u ≤ Xnorm q u.mean + Ynorm u := le_add_of_nonneg_left (Xnorm_nonneg q u.mean)
    _ ≤ size q w f u := le_add_of_nonneg_right (abs_nonneg (f - w))

/-- If the phase-normalized amplitude is controlled by the oscillatory norm,
every prescribed positive amplitude window still exhausts a neighborhood. -/
theorem amplitude_cut {b : ℝ → Flow} {q l w : ℝ} (L W : ℝ → ℝ) (P : ℝ → Oscillation)
    (norm : Oscillation → ℝ) (hn : ∀ u, norm u ≤ Ynorm u) (C : ℝ) (hC : 0 < C)
    (he : ∃ r : ℝ, 0 < r ∧ ∀ t f u, |t-l| < r → size q w f u < r →
      Periodic q t f (b t).vel u →
      ∃ x : ℝ, 0 < x ∧ x ≤ C * norm u ∧ t = L x ∧ f = W x ∧ Translate u (P x)) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t f u, |t-l| < η →
      size q w f u < η → Periodic q t f (b t).vel u →
      ∃ x ∈ Ioo 0 ε, t = L x ∧ f = W x ∧ Translate u (P x) := by
  obtain ⟨r, hr, hex⟩ := he
  intro ε hε
  refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), ?_⟩
  intro t f u ht hs hp
  obtain ⟨x, hx, hbound, hbranch⟩ :=
    hex t f u (ht.trans_le (min_le_left _ _)) (hs.trans_le (min_le_left _ _)) hp
  have hu : norm u < ε / C :=
    ((hn u).trans (Ynorm_le_size q w f u)).trans_lt (hs.trans_le (min_le_right _ _))
  exact ⟨x, ⟨hx, hbound.trans_lt ((lt_div_iff₀' hC).mp hu)⟩, hbranch⟩

#print axioms Xnorm_nonneg
#print axioms Ynorm_le_size
#print axioms amplitude_cut

end Karman.Wake
