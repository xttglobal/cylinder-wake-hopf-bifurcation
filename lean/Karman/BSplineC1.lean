import Karman.BaseTame2

/-! # The Cox–de Boor splines of `BaseFlow` are C¹ across their knots (given the knot data)

`notes/lean/convcart-rep-done.md`. The perturbation stream of `BaseFlow` is built from the degree-12
Cox–de Boor basis `basis` with the half-open convention at the knots. Its gradient is continuous across the
spline seams exactly when the knot vectors have no repeated interior knots. Proved here:

* `basis_two_eq`: the degree-2 basis is the explicit expression `B2` of its four knots.
* `B2_distinct`: for t₀ < t₁ < t₂ < t₃, `B2` is the truncated-power expression
  (t₃ − t₀) Σ_r (t_r − x)₊² / Π_{s≠r} (t_r − t_s) at every x (a C¹ function of x): `contDiff_B2_distinct`.
* `B2_aaab`, `B2_aabc` (on x > a) and `B2_abcc`, `B2_abbb` (on x < c, x < b): the clamped end windows.
* `contDiffOn_basis_of_two`: if every degree-2 basis function with index in [i, i + d] is C¹ on an open set U,
  the degree-(d + 2) basis function i is C¹ on U (Cox–de Boor recursion, affine coefficients).

The knot data of `BaseData` are read from `include_str` tables, which the kernel is not made to read; the
facts used about them (strictly increasing knots) enter as explicit hypotheses (`RadialKnotsData`,
`AngularKnotsData`), checked exactly by `notes/lean/knots_check.py`.
-/

noncomputable section
namespace Karman.Wake.Base
open Real Filter Set

open private basis radialKnot reflectedKnot angularBasis from Karman.BaseFlow

/-! ## Degree 2 -/

/-- The indicator of [a, b). -/
def ind (a b x : ℝ) : ℝ := if a ≤ x ∧ x < b then 1 else 0

/-- The degree-2 Cox–de Boor function of four knots (zero denominators give zero). -/
def B2 (t0 t1 t2 t3 x : ℝ) : ℝ :=
  (x - t0) / (t2 - t0) * ((x - t0) / (t1 - t0) * ind t0 t1 x + (t2 - x) / (t2 - t1) * ind t1 t2 x) +
    (t3 - x) / (t3 - t1) * ((x - t1) / (t2 - t1) * ind t1 t2 x + (t3 - x) / (t3 - t2) * ind t2 t3 x)

lemma basis_two_eq (knot : ℕ → ℝ) (x : ℝ) (j : ℕ) :
    basis knot x 2 j = B2 (knot j) (knot (j + 1)) (knot (j + 2)) (knot (j + 3)) x := by
  simp only [basis_succ, basis_zero, B2, ind]

/-- `u₊²`. -/
def pp (u : ℝ) : ℝ := max u 0 ^ 2

lemma contDiff_pp : ContDiff ℝ 1 pp := by
  have d : ∀ u : ℝ, HasDerivAt pp (2 * max u 0) u := fun u => by
    have := hasDerivAt_posPow 0 u
    norm_num at this
    exact this
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (d u).differentiableAt, ?_⟩
  rw [show deriv pp = fun u => 2 * max u 0 from funext fun u => (d u).deriv]
  exact continuous_const.mul (continuous_id.max continuous_const)

lemma contDiff_pp_sub (a : ℝ) : ContDiff ℝ 1 (fun x : ℝ => pp (a - x)) :=
  contDiff_pp.comp (contDiff_const.sub contDiff_id)

lemma contDiff_pp_sub' (a : ℝ) : ContDiff ℝ 1 (fun x : ℝ => pp (x - a)) :=
  contDiff_pp.comp (contDiff_id.sub contDiff_const)

lemma pp_of_nonpos {u : ℝ} (h : u ≤ 0) : pp u = 0 := by
  simp [pp, max_eq_right h]

lemma pp_of_nonneg {u : ℝ} (h : 0 ≤ u) : pp u = u ^ 2 := by
  simp [pp, max_eq_left h]

/-- The truncated-power form of the degree-2 B-spline with simple knots. -/
def TP (t0 t1 t2 t3 x : ℝ) : ℝ :=
  (t3 - t0) * (pp (t0 - x) / ((t0 - t1) * (t0 - t2) * (t0 - t3)) +
    pp (t1 - x) / ((t1 - t0) * (t1 - t2) * (t1 - t3)) +
    pp (t2 - x) / ((t2 - t0) * (t2 - t1) * (t2 - t3)) +
    pp (t3 - x) / ((t3 - t0) * (t3 - t1) * (t3 - t2)))

lemma contDiff_TP (t0 t1 t2 t3 : ℝ) : ContDiff ℝ 1 (TP t0 t1 t2 t3) := by
  unfold TP
  exact contDiff_const.mul (((((contDiff_pp_sub t0).div_const _).add ((contDiff_pp_sub t1).div_const _)).add
    ((contDiff_pp_sub t2).div_const _)).add ((contDiff_pp_sub t3).div_const _))

lemma ind_one {a b x : ℝ} (h1 : a ≤ x) (h2 : x < b) : ind a b x = 1 := by
  unfold ind; rw [if_pos ⟨h1, h2⟩]

lemma ind_zero_lt {a b x : ℝ} (h : x < a) : ind a b x = 0 := by
  unfold ind; rw [if_neg]; intro h'; linarith [h'.1]

lemma ind_zero_ge {a b x : ℝ} (h : b ≤ x) : ind a b x = 0 := by
  unfold ind; rw [if_neg]; intro h'; linarith [h'.2]

/-- **Simple knots: `B2` is the truncated-power expression at every x.** -/
lemma B2_distinct {t0 t1 t2 t3 : ℝ} (h01 : t0 < t1) (h12 : t1 < t2) (h23 : t2 < t3) (x : ℝ) :
    B2 t0 t1 t2 t3 x = TP t0 t1 t2 t3 x := by
  have a10 : t1 - t0 ≠ 0 := (sub_pos.2 h01).ne'
  have a20 : t2 - t0 ≠ 0 := (sub_pos.2 (h01.trans h12)).ne'
  have a30 : t3 - t0 ≠ 0 := (sub_pos.2 ((h01.trans h12).trans h23)).ne'
  have a21 : t2 - t1 ≠ 0 := (sub_pos.2 h12).ne'
  have a31 : t3 - t1 ≠ 0 := (sub_pos.2 (h12.trans h23)).ne'
  have a32 : t3 - t2 ≠ 0 := (sub_pos.2 h23).ne'
  have b01 : t0 - t1 ≠ 0 := (sub_neg.2 h01).ne
  have b02 : t0 - t2 ≠ 0 := (sub_neg.2 (h01.trans h12)).ne
  have b03 : t0 - t3 ≠ 0 := (sub_neg.2 ((h01.trans h12).trans h23)).ne
  have b12 : t1 - t2 ≠ 0 := (sub_neg.2 h12).ne
  have b13 : t1 - t3 ≠ 0 := (sub_neg.2 (h12.trans h23)).ne
  have b23 : t2 - t3 ≠ 0 := (sub_neg.2 h23).ne
  unfold B2 TP
  rcases lt_or_ge x t0 with hx0 | hx0
  · rw [ind_zero_lt hx0, ind_zero_lt (hx0.trans h01), ind_zero_lt ((hx0.trans h01).trans h12),
      pp_of_nonneg (by linarith), pp_of_nonneg (by linarith), pp_of_nonneg (by linarith),
      pp_of_nonneg (by linarith)]
    field_simp
    ring
  rcases lt_or_ge x t1 with hx1 | hx1
  · rw [ind_one hx0 hx1, ind_zero_lt hx1, ind_zero_lt (hx1.trans h12),
      pp_of_nonpos (by linarith), pp_of_nonneg (by linarith), pp_of_nonneg (by linarith),
      pp_of_nonneg (by linarith)]
    field_simp
    ring
  rcases lt_or_ge x t2 with hx2 | hx2
  · rw [ind_zero_ge hx1, ind_one hx1 hx2, ind_zero_lt hx2,
      pp_of_nonpos (by linarith), pp_of_nonpos (by linarith), pp_of_nonneg (by linarith),
      pp_of_nonneg (by linarith)]
    field_simp
    ring
  rcases lt_or_ge x t3 with hx3 | hx3
  · rw [ind_zero_ge hx1, ind_zero_ge hx2, ind_one hx2 hx3,
      pp_of_nonpos (by linarith), pp_of_nonpos (by linarith), pp_of_nonpos (by linarith),
      pp_of_nonneg (by linarith)]
    field_simp
    ring
  · rw [ind_zero_ge hx1, ind_zero_ge hx2, ind_zero_ge hx3,
      pp_of_nonpos (by linarith), pp_of_nonpos (by linarith), pp_of_nonpos (by linarith),
      pp_of_nonpos (by linarith)]
    ring

/-- Four equal knots: `B2 = 0`. -/
lemma B2_aaaa (a x : ℝ) : B2 a a a a x = 0 := by
  simp [B2]

/-- Knots a, a, a, b (a < b), on x > a: `B2 = (b − x)₊² / (b − a)²`. -/
lemma B2_aaab {a b x : ℝ} (hab : a < b) (hx : a < x) : B2 a a a b x = pp (b - x) / (b - a) ^ 2 := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  unfold B2
  simp only [sub_self, div_zero, zero_mul, zero_add]
  rcases lt_or_ge x b with hxb | hxb
  · rw [ind_one hx.le hxb, pp_of_nonneg (by linarith)]
    field_simp
  · rw [ind_zero_ge hxb, pp_of_nonpos (by linarith)]
    simp

/-- Knots a, a, b, c (a < b < c), on x > a. -/
lemma B2_aabc {a b c x : ℝ} (hab : a < b) (hbc : b < c) (hx : a < x) :
    B2 a a b c x = -(c - a) / ((b - a) ^ 2 * (c - b)) * pp (b - x) + 1 / ((c - a) * (c - b)) * pp (c - x) := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hca : c - a ≠ 0 := (sub_pos.2 (hab.trans hbc)).ne'
  have hcb : c - b ≠ 0 := (sub_pos.2 hbc).ne'
  unfold B2
  simp only [sub_self, div_zero, zero_mul, zero_add]
  rcases lt_or_ge x b with hxb | hxb
  · rw [ind_one hx.le hxb, ind_zero_lt hxb, pp_of_nonneg (by linarith), pp_of_nonneg (by linarith)]
    field_simp
    ring
  rcases lt_or_ge x c with hxc | hxc
  · rw [ind_zero_ge hxb, ind_one hxb hxc, pp_of_nonpos (by linarith), pp_of_nonneg (by linarith)]
    field_simp
    ring
  · rw [ind_zero_ge hxb, ind_zero_ge hxc, pp_of_nonpos (by linarith), pp_of_nonpos (by linarith)]
    ring

/-- Knots a, b, c, c (a < b < c), on x < c. -/
lemma B2_abcc {a b c x : ℝ} (hab : a < b) (hbc : b < c) (hx : x < c) :
    B2 a b c c x = 1 / ((c - a) * (b - a)) * pp (x - a) + -(c - a) / ((c - b) ^ 2 * (b - a)) * pp (x - b) := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hca : c - a ≠ 0 := (sub_pos.2 (hab.trans hbc)).ne'
  have hcb : c - b ≠ 0 := (sub_pos.2 hbc).ne'
  unfold B2
  simp only [sub_self, div_zero, zero_mul, add_zero]
  rcases lt_or_ge x a with hxa | hxa
  · rw [ind_zero_lt hxa, ind_zero_lt (hxa.trans hab), pp_of_nonpos (by linarith), pp_of_nonpos (by linarith)]
    ring
  rcases lt_or_ge x b with hxb | hxb
  · rw [ind_one hxa hxb, ind_zero_lt hxb, pp_of_nonneg (by linarith), pp_of_nonpos (by linarith)]
    field_simp
    ring
  · rw [ind_zero_ge hxb, ind_one hxb hx, pp_of_nonneg (by linarith), pp_of_nonneg (by linarith)]
    field_simp
    ring

/-- Knots a, b, b, b (a < b), on x < b. -/
lemma B2_abbb {a b x : ℝ} (hab : a < b) (hx : x < b) : B2 a b b b x = pp (x - a) / (b - a) ^ 2 := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  unfold B2
  simp only [sub_self, div_zero, zero_mul, add_zero]
  rcases lt_or_ge x a with hxa | hxa
  · rw [ind_zero_lt hxa, pp_of_nonpos (by linarith)]
    simp
  · rw [ind_one hxa hx, pp_of_nonneg (by linarith)]
    field_simp

/-! ## The recursion -/

/-- **C¹ propagates up the Cox–de Boor recursion**: if the degree-2 functions with index in [i, i + d] are
C¹ on U, so is the degree-(d + 2) function i. -/
lemma contDiffOn_basis_of_two (knot : ℕ → ℝ) {U : Set ℝ} :
    ∀ d i, (∀ j, i ≤ j → j ≤ i + d → ContDiffOn ℝ 1 (fun x => basis knot x 2 j) U) →
      ContDiffOn ℝ 1 (fun x => basis knot x (d + 2) i) U := by
  intro d
  induction d with
  | zero => intro i h; exact h i le_rfl (by omega)
  | succ d ih =>
    intro i h
    have h1 := ih i fun j hj1 hj2 => h j hj1 (by omega)
    have h2 := ih (i + 1) fun j hj1 hj2 => h j (by omega) (by omega)
    have e : (fun x => basis knot x (d + 1 + 2) i) = fun x =>
        (x - knot i) / (knot (i + (d + 2) + 1) - knot i) * basis knot x (d + 2) i +
        (knot (i + (d + 2) + 2) - x) / (knot (i + (d + 2) + 2) - knot (i + 1)) *
          basis knot x (d + 2) (i + 1) :=
      funext fun x => basis_succ knot x (d + 2) i
    rw [e]
    exact (((contDiffOn_id.sub contDiffOn_const).div_const _).mul h1).add
      (((contDiffOn_const.sub contDiffOn_id).div_const _).mul h2)

end Karman.Wake.Base
