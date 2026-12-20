import Karman.WakeSteady

/-! # Selection and uniqueness of the steady wake pair -/

namespace Karman.Wake

variable {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]

/-- Choose a fixed point in the rectangle when one exists, defaulting to its center. -/
noncomputable def wakeChosen (o : Near × Outer) (F : Near × Outer → Near × Outer) : Near × Outer := by
  classical
  exact if h : ∃ x ∈ wakeRect o, F x = x then Classical.choose h else o

theorem wake_chosen (o : Near × Outer) (F : Near × Outer → Near × Outer) (x : Near × Outer)
    (hx : x ∈ wakeRect o) (hf : F x = x) (hu : ∀ y ∈ wakeRect o, F y = y → x = y) :
    wakeChosen o F = x := by
  have h : ∃ y ∈ wakeRect o, F y = y := ⟨x, hx, hf⟩
  rw [wakeChosen, dif_pos h]
  exact (hu _ (Classical.choose_spec h).1 (Classical.choose_spec h).2).symm

/-- For two fixed points the difference estimates force both distances to vanish. -/
theorem wake_pair_unique (x y : Near × Outer) (h : ∃ a r : ℝ,
    a ≤ nearDist x y + (Box.e : ℝ) * outerDist x y ∧
    r ≤ ((Box.T + Box.T0 * Box.C * Box.slope) : ℝ) * outerDist x y + (Box.u : ℝ) * a ∧
    nearDist x y ≤ (Box.b : ℝ) * r ∧
    outerDist x y ≤ (Box.C : ℝ) * ((Box.D : ℝ) * r +
      ((Box.D1 + Box.D0 * Box.C * Box.slope) : ℝ) * outerDist x y +
      2 * (Box.K : ℝ) * innerE * a)) : x = y := by
  obtain ⟨a, r, ha, hr, hn, ho⟩ := h
  obtain ⟨h₁, h₂⟩ := difference_rows ha hr hn ho
  obtain ⟨_, _, _, hxx, hxm, hmx, hmm, _⟩ := steady_box
  have hx : 0 ≤ nearDist x y := div_nonneg dist_nonneg (by norm_num)
  have hm : 0 ≤ outerDist x y := dist_nonneg
  have hnear := h₁.trans (add_le_add (mul_le_mul_of_nonneg_right hxx hx)
    (mul_le_mul_of_nonneg_right hxm hm))
  have houter := h₂.trans (add_le_add (mul_le_mul_of_nonneg_right hmx hx)
    (mul_le_mul_of_nonneg_right hmm hm))
  have hd : dist x y = max (50 * nearDist x y) (outerDist x y) := (wake_product Near Outer x).1 x y
  apply dist_eq_zero.mp
  rw [hd]
  exact le_antisymm (max_le (by linarith only [hx, hm, hnear, houter])
    (by linarith only [hx, hm, hnear, houter])) (le_max_of_le_right hm)

#print axioms wake_chosen
#print axioms wake_pair_unique

end Karman.Wake
