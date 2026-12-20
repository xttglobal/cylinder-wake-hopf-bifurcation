import Karman.BSplineC1

/-! # The interior spline stream is C¹ off the clamped ends, given the knot data

`notes/lean/convcart-rep-done.md`. With the two knot hypotheses below (data facts of `BaseData`, which the
kernel is not made to read from the `include_str` tables; checked exactly by `notes/lean/knots_check.py`):

* `radial_c1`: each radial basis function of degree 12 is C¹ on bx 0 < ξ < bx 174 (the clamped end windows
  are handled by `B2_aaab`, `B2_aabc`, `B2_abcc`, `B2_abbb`);
* `angularBasis_c1`: each folded angular basis function is C¹ on the whole line (the reflected knot vector is
  strictly increasing, `reflected_lt`);
* **`contDiffOn_interior`**: for every l, (ξ, θ) ↦ `interior l ξ θ` is C¹ on (bx 0, bx 174) × ℝ, so its
  gradient is continuous across every spline seam ξ = knot, θ = knot of that region.
-/

noncomputable section
namespace Karman.Wake.Base
open Real Filter Set

open private basis radialKnot reflectedKnot angularBasis from Karman.BaseFlow

/-- **Data hypothesis (BLOCKED: data fact).** The 175 log-radius knots are strictly increasing. -/
def RadialKnotsData : Prop := ∀ m, m < 174 → bx m < bx (m + 1)

/-- **Data hypothesis (BLOCKED: data fact).** Angular mesh i has at least 12 spans, runs from 0 to 11 and is
strictly increasing. -/
def AngularKnotsData (i : ℕ) : Prop :=
  12 ≤ spans i ∧ angleKnot i 0 = 0 ∧ angleKnot i (spans i) = 11 ∧
    ∀ j, j < spans i → angleKnot i j < angleKnot i (j + 1)

/-! ## Radial -/

lemma rk_low {r : ℕ} (h : r ≤ 186) : radialKnot r = bx (r - 12) := by
  show bx (min (r - 12) 174) = bx (r - 12)
  rw [min_eq_left (by omega)]

lemma rk_high {r : ℕ} (h : 186 ≤ r) : radialKnot r = bx 174 := by
  show bx (min (r - 12) 174) = bx 174
  rw [min_eq_right (by omega)]

lemma radial_two (hR : RadialKnotsData) (j : ℕ) :
    ContDiffOn ℝ 1 (fun x => basis radialKnot x 2 j) (Ioo (bx 0) (bx 174)) := by
  have e := basis_two_eq radialKnot
  rcases (show j ≤ 9 ∨ j = 10 ∨ j = 11 ∨ (12 ≤ j ∧ j ≤ 183) ∨ j = 184 ∨ j = 185 ∨ 186 ≤ j by omega) with
    h | rfl | rfl | ⟨h1, h2⟩ | rfl | rfl | h
  · refine (contDiffOn_const (c := (0 : ℝ))).congr fun x _ => ?_
    show basis radialKnot x 2 j = _
    rw [e, rk_low (r := j) (by omega), rk_low (r := j + 1) (by omega), rk_low (r := j + 2) (by omega),
      rk_low (r := j + 3) (by omega), show j - 12 = 0 by omega, show j + 1 - 12 = 0 by omega,
      show j + 2 - 12 = 0 by omega, show j + 3 - 12 = 0 by omega]
    exact B2_aaaa _ _
  · have h01 : bx 0 < bx 1 := hR 0 (by norm_num)
    refine ((contDiff_pp_sub (bx 1)).div_const ((bx 1 - bx 0) ^ 2)).contDiffOn.congr fun x hx => ?_
    show basis radialKnot x 2 _ = _
    rw [e]
    show B2 (bx 0) (bx 0) (bx 0) (bx 1) x = pp (bx 1 - x) / (bx 1 - bx 0) ^ 2
    exact B2_aaab h01 hx.1
  · have h01 : bx 0 < bx 1 := hR 0 (by norm_num)
    have h12 : bx 1 < bx 2 := hR 1 (by norm_num)
    refine (((contDiff_const (c := -(bx 2 - bx 0) / ((bx 1 - bx 0) ^ 2 * (bx 2 - bx 1)))).mul
      (contDiff_pp_sub (bx 1))).add ((contDiff_const (c := 1 / ((bx 2 - bx 0) * (bx 2 - bx 1)))).mul
      (contDiff_pp_sub (bx 2)))).contDiffOn.congr fun x hx => ?_
    show basis radialKnot x 2 _ = _
    rw [e]
    show B2 (bx 0) (bx 0) (bx 1) (bx 2) x = _
    exact B2_aabc h01 h12 hx.1
  · refine (contDiff_TP (bx (j - 12)) (bx (j - 12 + 1)) (bx (j - 12 + 1 + 1))
      (bx (j - 12 + 1 + 1 + 1))).contDiffOn.congr fun x _ => ?_
    show basis radialKnot x 2 j = _
    rw [e, rk_low (r := j) (by omega), rk_low (r := j + 1) (by omega), rk_low (r := j + 2) (by omega),
      rk_low (r := j + 3) (by omega), show j + 1 - 12 = j - 12 + 1 by omega,
      show j + 2 - 12 = j - 12 + 1 + 1 by omega, show j + 3 - 12 = j - 12 + 1 + 1 + 1 by omega]
    exact B2_distinct (hR _ (by omega)) (hR _ (by omega)) (hR _ (by omega)) x
  · have h1 : bx 172 < bx 173 := hR 172 (by norm_num)
    have h2 : bx 173 < bx 174 := hR 173 (by norm_num)
    refine (((contDiff_const (c := 1 / ((bx 174 - bx 172) * (bx 173 - bx 172)))).mul
      (contDiff_pp_sub' (bx 172))).add
      ((contDiff_const (c := -(bx 174 - bx 172) / ((bx 174 - bx 173) ^ 2 * (bx 173 - bx 172)))).mul
      (contDiff_pp_sub' (bx 173)))).contDiffOn.congr fun x hx => ?_
    show basis radialKnot x 2 _ = _
    rw [e]
    show B2 (bx 172) (bx 173) (bx 174) (bx 174) x = _
    exact B2_abcc h1 h2 hx.2
  · have h2 : bx 173 < bx 174 := hR 173 (by norm_num)
    refine ((contDiff_pp_sub' (bx 173)).div_const ((bx 174 - bx 173) ^ 2)).contDiffOn.congr fun x hx => ?_
    show basis radialKnot x 2 _ = _
    rw [e]
    show B2 (bx 173) (bx 174) (bx 174) (bx 174) x = pp (x - bx 173) / (bx 174 - bx 173) ^ 2
    exact B2_abbb h2 hx.2
  · refine (contDiffOn_const (c := (0 : ℝ))).congr fun x _ => ?_
    show basis radialKnot x 2 j = _
    rw [e, rk_high (r := j) h, rk_high (r := j + 1) (by omega), rk_high (r := j + 2) (by omega),
      rk_high (r := j + 3) (by omega)]
    exact B2_aaaa _ _

/-- **Each radial basis function of degree 12 is C¹ on (bx 0, bx 174).** -/
lemma radial_c1 (hR : RadialKnotsData) (i : ℕ) :
    ContDiffOn ℝ 1 (fun ξ => basis radialKnot ξ 12 i) (Ioo (bx 0) (bx 174)) :=
  contDiffOn_basis_of_two radialKnot 10 i fun j _ _ => radial_two hR j

/-! ## Angular -/

lemma reflected_eq (i r : ℕ) : reflectedKnot i r =
    if r < 12 then -angleKnot i (12 - r)
    else if r ≤ spans i + 12 then angleKnot i (r - 12)
    else 22 - angleKnot i (2 * spans i + 12 - r) := rfl

/-- The reflected angular knot vector is strictly increasing on its first `spans i + 25` entries. -/
lemma reflected_lt {i : ℕ} (hA : AngularKnotsData i) {m : ℕ} (hm : m < spans i + 24) :
    reflectedKnot i m < reflectedKnot i (m + 1) := by
  obtain ⟨hn, h0, h11, hlt⟩ := hA
  rw [reflected_eq, reflected_eq]
  rcases (show m + 1 < 12 ∨ m = 11 ∨ (12 ≤ m ∧ m + 1 ≤ spans i + 12) ∨ m = spans i + 12 ∨
      spans i + 13 ≤ m by omega) with h | h | h | h | h
  · rw [if_pos (show m < 12 by omega), if_pos h]
    have := hlt (11 - m) (by omega)
    rw [show 11 - m + 1 = 12 - m by omega] at this
    rw [show 12 - (m + 1) = 11 - m by omega]
    linarith
  · subst h
    rw [if_pos (show (11 : ℕ) < 12 by norm_num), if_neg (show ¬ (11 + 1 : ℕ) < 12 by norm_num),
      if_pos (show 11 + 1 ≤ spans i + 12 by omega)]
    have := hlt 0 (by omega)
    simp only [zero_add, h0] at this
    show -angleKnot i 1 < angleKnot i 0
    rw [h0]
    linarith
  · rw [if_neg (show ¬ m < 12 by omega), if_pos (show m ≤ spans i + 12 by omega),
      if_neg (show ¬ m + 1 < 12 by omega), if_pos h.2]
    have := hlt (m - 12) (by omega)
    rw [show m - 12 + 1 = m + 1 - 12 by omega] at this
    exact this
  · subst h
    rw [if_neg (show ¬ spans i + 12 < 12 by omega), if_pos (le_refl _),
      if_neg (show ¬ spans i + 12 + 1 < 12 by omega), if_neg (show ¬ spans i + 12 + 1 ≤ spans i + 12 by omega),
      show spans i + 12 - 12 = spans i by omega,
      show 2 * spans i + 12 - (spans i + 12 + 1) = spans i - 1 by omega, h11]
    have := hlt (spans i - 1) (by omega)
    rw [show spans i - 1 + 1 = spans i by omega, h11] at this
    linarith
  · rw [if_neg (show ¬ m < 12 by omega), if_neg (show ¬ m ≤ spans i + 12 by omega),
      if_neg (show ¬ m + 1 < 12 by omega), if_neg (show ¬ m + 1 ≤ spans i + 12 by omega)]
    have := hlt (2 * spans i + 11 - m) (by omega)
    rw [show 2 * spans i + 11 - m + 1 = 2 * spans i + 12 - m by omega] at this
    rw [show 2 * spans i + 12 - (m + 1) = 2 * spans i + 11 - m by omega]
    linarith

lemma reflected_two {i : ℕ} (hA : AngularKnotsData i) {j : ℕ} (hj : j + 3 ≤ spans i + 24) :
    ContDiff ℝ 1 (fun x => basis (reflectedKnot i) x 2 j) := by
  have e : (fun x => basis (reflectedKnot i) x 2 j) = TP (reflectedKnot i j) (reflectedKnot i (j + 1))
      (reflectedKnot i (j + 1 + 1)) (reflectedKnot i (j + 1 + 1 + 1)) := funext fun x => by
    rw [basis_two_eq]
    exact B2_distinct (reflected_lt hA (by omega)) (reflected_lt hA (by omega))
      (reflected_lt hA (by omega)) x
  rw [e]
  exact contDiff_TP _ _ _ _

lemma reflected_c1 {i : ℕ} (hA : AngularKnotsData i) {m : ℕ} (hm : m ≤ spans i + 11) :
    ContDiff ℝ 1 (fun t => basis (reflectedKnot i) t 12 m) :=
  contDiffOn_univ.1 (contDiffOn_basis_of_two (reflectedKnot i) (U := univ) 10 m
    fun j _ hj2 => (reflected_two hA (by omega)).contDiffOn)

/-- **Each folded angular basis function in use (j < spans i) is C¹ on the line.** -/
lemma angularBasis_c1 {i : ℕ} (hA : AngularKnotsData i) {j : ℕ} (hj : j < spans i) :
    ContDiff ℝ 1 (fun θ => angularBasis i j θ) := by
  have hn := hA.1
  have hB : ∀ m, m ≤ spans i + 11 → ContDiff ℝ 1 (fun θ => basis (reflectedKnot i) (11 * θ / π) 12 m) :=
    fun m hm => (reflected_c1 hA hm).comp ((contDiff_const.mul contDiff_id).div_const π)
  unfold angularBasis
  dsimp only
  by_cases h1 : j < 6
  · simp only [h1, if_true]; exact (hB _ (by omega)).sub (hB _ (by omega))
  · by_cases h2 : j < spans i - 6
    · simp only [h1, h2, if_true, if_false]; exact hB _ (by omega)
    · simp only [h1, h2, if_false]; exact (hB _ (by omega)).sub (hB _ (by omega))

/-! ## The interior stream -/

/-- **The interior spline stream is C¹ on (bx 0, bx 174) × ℝ**, given the knot data. -/
theorem contDiffOn_interior (hR : RadialKnotsData) (hA : ∀ i, 2 ≤ i → i < 186 → AngularKnotsData i)
    (l : ℝ) : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => interior l q.1 q.2) (Ioo (bx 0) (bx 174) ×ˢ univ) := by
  unfold interior
  dsimp only
  refine ContDiffOn.sub (ContDiffOn.sum fun i hi => ?_) ?_
  · have hi' := Finset.mem_Ico.1 hi
    refine ContDiffOn.mul ((radial_c1 hR i).comp contDiffOn_fst fun q hq => hq.1) ?_
    refine (ContDiff.sum fun j hj => ?_).contDiffOn
    exact contDiff_const.mul ((angularBasis_c1 (hA i hi'.1 hi'.2) (Finset.mem_range.1 hj)).comp contDiff_snd)
  · exact (((contDiff_const.add (contDiff_const.mul contDiff_fst)).mul contDiff_fst.neg.exp).mul
      (Real.contDiff_sin.comp contDiff_snd)).contDiffOn

end Karman.Wake.Base

#print axioms Karman.Wake.Base.B2_distinct
#print axioms Karman.Wake.Base.contDiffOn_basis_of_two
#print axioms Karman.Wake.Base.radial_c1
#print axioms Karman.Wake.Base.angularBasis_c1
#print axioms Karman.Wake.Base.contDiffOn_interior
