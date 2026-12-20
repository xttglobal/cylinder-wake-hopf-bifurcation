import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum

/-!
# Bounds on the branch slopes and Strouhal number

The frequency slope uses the cancellation in `(i*a + y)/a = i + y/a`.
We retain the unrounded endpoints for `a` through the energy calculation.
-/

open Real

namespace Karman.Wake

section
variable {a b c d x y : ℝ}

private theorem widen (hx : x ∈ Set.Ioo a b) (h₁ : c < a) (h₂ : b < d) :
    x ∈ Set.Ioo c d :=
  ⟨h₁.trans hx.1, hx.2.trans h₂⟩

private theorem sum_bounds (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo c d) :
    x + y ∈ Set.Ioo (a + c) (b + d) :=
  ⟨add_lt_add hx.1 hy.1, add_lt_add hx.2 hy.2⟩

private theorem diff_bounds (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo c d) :
    x - y ∈ Set.Ioo (a - d) (b - c) := by
  simp only [sub_eq_add_neg]
  exact sum_bounds hx ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩

private theorem scale_bounds (hx : x ∈ Set.Ioo a b) (hc : 0 < c) :
    c * x ∈ Set.Ioo (c * a) (c * b) :=
  ⟨mul_lt_mul_of_pos_left hx.1 hc, mul_lt_mul_of_pos_left hx.2 hc⟩

private theorem product_bounds (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo c d)
    (ha : 0 < a) (hc : 0 < c) :
    x * y ∈ Set.Ioo (a * c) (b * d) :=
  ⟨mul_lt_mul_of_pos hx.1 hy.1 ha (hc.trans hy.1),
    mul_lt_mul_of_pos' hx.2 hy.2 (hc.trans hy.1) ((ha.trans hx.1).trans hx.2)⟩

private theorem ratio_bounds (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo c d)
    (ha : 0 < a) (hc : 0 < c) :
    x / y ∈ Set.Ioo (a / d) (b / c) :=
  ⟨div_lt_div₀ hx.1 hy.2.le (ha.trans hx.1).le (hc.trans hy.1),
    div_lt_div₀ hx.2 hy.1.le ((ha.trans hx.1).trans hx.2).le hc⟩

end

private theorem energy_bounds {a p : ℝ}
    (ha : a ∈ Set.Ioo (0.00156494 / 0.09870) (0.0043421 / 0.09567))
    (hp : p ∈ Set.Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186)) :
    p^2/(4*a) ∈ Set.Ioo 17.87 51.40 := by
  have hsq := product_bounds hp hp (by norm_num) (by norm_num)
  have hden := scale_bounds ha (by norm_num : (0 : ℝ) < 4)
  rw [sq]
  exact widen (ratio_bounds hsq hden (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

private theorem strouhal_bounds {l w u : ℝ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hw : w ∈ Set.Ioo 8.5560509 8.5560587)
    (hu : u ∈ Set.Ioo 0.5625 1.3581) :
    w/(π*l) ∈ Set.Ioo 0.11607050 0.11607069 ∧
    (u - w/l)/(2*π*l) ∈ Set.Ioo 0.001342 0.006739 := by
  have hπ : π ∈ Set.Ioo 3.14159265358979323846 3.14159265358979323847 :=
    ⟨pi_gt_d20, pi_lt_d20⟩
  have hπl := product_bounds hπ hl (by norm_num) (by norm_num)
  constructor
  · exact widen (ratio_bounds hw hπl (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  · have hnum := diff_bounds hu (ratio_bounds hw hl (by norm_num) (by norm_num))
    have hden := scale_bounds hπl (by norm_num : (0 : ℝ) < 2)
    rw [mul_assoc]
    exact widen (ratio_bounds hnum hden (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

theorem side_bounds {l w r i x y p : ℝ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hw : w ∈ Set.Ioo 8.5560509 8.5560587)
    (hr : r ∈ Set.Ioo 0.09567 0.09870) (hi : i ∈ Set.Ioo 0.39844 0.40147)
    (hx : x ∈ Set.Ioo 0.00156494 0.0043421) (hy : y ∈ Set.Ioo 0.0074500 0.0151670)
    (hp : p ∈ Set.Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186)) :
    let a := x/r
    let b := i*a + y
    a ∈ Set.Ioo 0.01584 0.04542 ∧ b ∈ Set.Ioo 0.01375 0.03341 ∧
    w/(π*l) ∈ Set.Ioo 0.11607050 0.11607069 ∧
    (b/a - w/l)/(2*π*l) ∈ Set.Ioo 0.001342 0.006739 ∧
    b/a ∈ Set.Ioo 0.5625 1.3581 ∧ p^2/(4*a) ∈ Set.Ioo 17.87 51.40 := by
  intro a b
  have ha := ratio_bounds hx hr (by norm_num) (by norm_num)
  have ha' : a ∈ Set.Ioo 0.01584 0.04542 := widen ha (by norm_num) (by norm_num)
  have hb := sum_bounds (product_bounds hi ha' (by norm_num) (by norm_num)) hy
  have hu : b/a ∈ Set.Ioo 0.5625 1.3581 := by
    have ha0 : 0 < a := lt_trans (by norm_num) ha'.1
    dsimp only [b]
    rw [add_div, mul_div_cancel_right₀ _ ha0.ne']
    exact widen (sum_bounds hi (ratio_bounds hy ha (by norm_num) (by norm_num)))
      (by norm_num) (by norm_num)
  obtain ⟨hst, hst'⟩ := strouhal_bounds hl hw hu
  exact ⟨ha', widen hb (by norm_num) (by norm_num), hst, hst', hu, energy_bounds ha hp⟩

#print axioms side_bounds

end Karman.Wake
