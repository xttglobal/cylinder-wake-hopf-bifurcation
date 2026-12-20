import Karman.Localization

/-! # Bounds around the reference point for the double check -/

namespace Karman.Wake

noncomputable section

def doubleDL : ℝ := max (23.46396844 - 23.463916) (23.464021 - 23.46396844)
def doubleDW : ℝ := max (8.55605483 - 8.556028) (8.556081 - 8.55605483)

private theorem bracket_radius {a b x : ℝ} (hx : x ∈ Set.Icc a b) (c : ℝ) :
    |x - c| ≤ max (c - a) (b - c) := by
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_left _ _)).trans
      ((neg_sub c a).le.trans (sub_le_sub_right hx.1 c))
  · exact (sub_le_sub_right hx.2 c).trans (le_max_right _ _)

theorem double_window (l w : ℝ) (hl : l ∈ Set.Ioo 23.4639607 23.4639762)
    (hw : w ∈ Set.Ioo 8.5560509 8.5560587) :
    |l - 23.46396844| ≤ doubleDL ∧ |w - 8.55605483| ≤ doubleDW ∧
    |(l - LC) / H0| ≤ 0.028 ∧
    (l - LC) / H0 = (23.46396844 - LC) / H0 + (l - 23.46396844) * (1 / H0) := by
  have hl' : l ∈ Set.Icc (23.463916 : ℝ) 23.464021 :=
    ⟨le_trans (by norm_num) hl.1.le, hl.2.le.trans (by norm_num)⟩
  have hw' : w ∈ Set.Icc (8.556028 : ℝ) 8.556081 :=
    ⟨le_trans (by norm_num) hw.1.le, hw.2.le.trans (by norm_num)⟩
  refine ⟨bracket_radius hl' _, bracket_radius hw' _, (scaled_on_inner hl').le, ?_⟩
  rw [← mul_div_assoc, mul_one, ← add_div, add_comm (23.46396844 - LC), sub_add_sub_cancel]

#print axioms double_window

end

end Karman.Wake
