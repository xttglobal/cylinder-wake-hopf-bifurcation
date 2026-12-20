import Karman.BSplineKnots

/-! # The matched polar stream is C¹ on the whole plane, with the no-slip values at the wall

`notes/lean/matched-c1-done.md`. Given the knot data (`RadialKnotsData`, `AngularKnotsData`, BLOCKED data
facts checked exactly by `notes/lean/knots_check.py`):

* `matched_contDiff`: (ξ, θ) ↦ `matched l ξ θ` is C¹ on ℝ². The seam ξ = bx 174: on ξ > bx 173 each radial
  basis function is `[ξ < bx 174] · q(ξ)` with q C¹ (`right_rep`), and 1 − χ vanishes for ξ ≥ bx 174, so
  (1 − χ) R_j = (1 − χ) q there. The wall ξ = bx 0: on ξ < bx 1 each radial basis function of index j ≥ 2 is
  `(ξ − bx 0)₊² · g(ξ)` with g C¹ (`left_final`: the knot bx 0 has multiplicity 13 − j ≤ 11 in degree 12).
* With the further data fact `WallKnotData` (bx 0 = 0, checked by the same script):
  `matched_wall`: matched l 0 θ = −sin θ, and `matched_wall_deriv`: ∂_ξ matched (0, θ) = −sin θ.
-/

noncomputable section
namespace Karman.Wake.Base
open Real Filter Set
open scoped Topology

open private basis radialKnot reflectedKnot angularBasis from Karman.BaseFlow

/-- **Data hypothesis (BLOCKED: data fact).** The first log-radius knot is 0 (the wall r = 1). -/
def WallKnotData : Prop := bx 0 = 0

lemma bx_mono (hR : RadialKnotsData) {m n : ℕ} (h : m ≤ n) (hn : n ≤ 174) : bx m ≤ bx n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih => exact (ih (by omega)).trans (hR n (by omega)).le

lemma bx_167_lt (hR : RadialKnotsData) : bx 167 < bx 174 :=
  (bx_mono hR (by norm_num : 167 ≤ 173) (by norm_num)).trans_lt (hR 173 (by norm_num))

lemma rk_ge_one (hR : RadialKnotsData) {r : ℕ} (h : 13 ≤ r) : bx 1 ≤ radialKnot r := by
  show bx 1 ≤ bx (min (r - 12) 174)
  exact bx_mono hR (by omega) (by omega)

/-! ## Near the wall -/

lemma left_zero (hR : RadialKnotsData) :
    ∀ d j, 13 ≤ j → ∀ x, x < bx 1 → basis radialKnot x d j = 0 := by
  intro d
  induction d with
  | zero =>
    intro j hj x hx
    rw [basis_zero, if_neg]
    rintro ⟨h1, -⟩
    linarith [rk_ge_one hR hj]
  | succ d ih =>
    intro j hj x hx
    rw [basis_succ, ih j hj x hx, ih (j + 1) (by omega) x hx]
    ring

lemma left_rep (hR : RadialKnotsData) : ∀ d j, ∃ q : ℝ → ℝ, ContDiff ℝ 1 q ∧ ∀ x, x < bx 1 →
    basis radialKnot x d j = (if bx 0 ≤ x then (x - bx 0) ^ (j + d - 12) else 0) * q x := by
  intro d
  induction d with
  | zero =>
    intro j
    rcases (show j ≤ 11 ∨ j = 12 ∨ 13 ≤ j by omega) with h | rfl | h
    · refine ⟨fun _ => 0, contDiff_const, fun x hx => ?_⟩
      rw [basis_zero, rk_low (r := j) (by omega), rk_low (r := j + 1) (by omega),
        show j - 12 = 0 by omega, show j + 1 - 12 = 0 by omega,
        if_neg (by rintro ⟨h1, h2⟩; linarith)]
      simp
    · refine ⟨fun _ => 1, contDiff_const, fun x hx => ?_⟩
      rw [basis_zero, rk_low (r := 12) (by omega), rk_low (r := 12 + 1) (by omega)]
      show (if bx 0 ≤ x ∧ x < bx 1 then (1 : ℝ) else 0) = (if bx 0 ≤ x then (x - bx 0) ^ 0 else 0) * 1
      by_cases ha : bx 0 ≤ x
      · rw [if_pos ⟨ha, hx⟩, if_pos ha]; ring
      · rw [if_neg (fun h => ha h.1), if_neg ha]; ring
    · refine ⟨fun _ => 0, contDiff_const, fun x hx => ?_⟩
      rw [left_zero hR 0 j h x hx]
      simp
  | succ d ih =>
    intro j
    rcases (show j ≤ 12 ∨ 13 ≤ j by omega) with h | h
    · obtain ⟨q1, hq1, e1⟩ := ih j
      obtain ⟨q2, hq2, e2⟩ := ih (j + 1)
      refine ⟨fun x => (radialKnot (j + d + 1) - bx 0)⁻¹ * (x - bx 0) ^ (j + d - 12 + 1 - (j + (d + 1) - 12)) *
          q1 x + (radialKnot (j + d + 2) - x) / (radialKnot (j + d + 2) - radialKnot (j + 1)) * q2 x,
        ?_, fun x hx => ?_⟩
      · exact ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow _)).mul hq1).add
          (((contDiff_const.sub contDiff_id).div_const _).mul hq2)
      · have hj : radialKnot j = bx 0 := by rw [rk_low (by omega), show j - 12 = 0 by omega]
        rw [basis_succ, e1 x hx, e2 x hx, hj, show j + 1 + d - 12 = j + (d + 1) - 12 by omega]
        beta_reduce
        by_cases ha : bx 0 ≤ x
        · simp only [if_pos ha]
          have hp : (x - bx 0) * (x - bx 0) ^ (j + d - 12) =
              (x - bx 0) ^ (j + (d + 1) - 12) * (x - bx 0) ^ (j + d - 12 + 1 - (j + (d + 1) - 12)) := by
            rw [← pow_succ', ← pow_add,
              show j + (d + 1) - 12 + (j + d - 12 + 1 - (j + (d + 1) - 12)) = j + d - 12 + 1 by omega]
          linear_combination ((radialKnot (j + d + 1) - bx 0)⁻¹ * q1 x) * hp
        · simp only [if_neg ha]
          ring
    · refine ⟨fun _ => 0, contDiff_const, fun x hx => ?_⟩
      rw [left_zero hR (d + 1) j h x hx]
      simp

/-- **Near the wall a radial basis function of index j ≥ 2 is (ξ − bx 0)₊² times a C¹ function.** -/
lemma left_final (hR : RadialKnotsData) {j : ℕ} (hj : 2 ≤ j) : ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧
    ∀ x, x < bx 1 → basis radialKnot x 12 j = pp (x - bx 0) * g x := by
  obtain ⟨q, hq, e⟩ := left_rep hR 12 j
  refine ⟨fun x => (x - bx 0) ^ (j - 2) * q x, ((contDiff_id.sub contDiff_const).pow _).mul hq,
    fun x hx => ?_⟩
  beta_reduce
  rw [e x hx, show j + 12 - 12 = 2 + (j - 2) by omega]
  by_cases ha : bx 0 ≤ x
  · rw [if_pos ha, pp_of_nonneg (by linarith), pow_add]
    ring
  · rw [if_neg ha, pp_of_nonpos (by linarith)]
    ring

/-! ## Near the seam -/

lemma right_rep (hR : RadialKnotsData) : ∀ d j, ∃ q : ℝ → ℝ, ContDiff ℝ 1 q ∧ ∀ x, bx 173 < x →
    basis radialKnot x d j = (if x < bx 174 then 1 else 0) * q x := by
  intro d
  induction d with
  | zero =>
    intro j
    rcases (show j ≤ 184 ∨ j = 185 ∨ 186 ≤ j by omega) with h | rfl | h
    · refine ⟨fun _ => 0, contDiff_const, fun x hx => ?_⟩
      have : radialKnot (j + 1) ≤ bx 173 := by
        rw [rk_low (by omega)]
        exact bx_mono hR (by omega) (by omega)
      rw [basis_zero, if_neg (by rintro ⟨-, h2⟩; linarith)]
      simp
    · refine ⟨fun _ => 1, contDiff_const, fun x hx => ?_⟩
      rw [basis_zero, rk_low (r := 185) (by omega), rk_low (r := 185 + 1) (by omega)]
      show (if bx 173 ≤ x ∧ x < bx 174 then (1 : ℝ) else 0) = (if x < bx 174 then 1 else 0) * 1
      by_cases h2 : x < bx 174
      · rw [if_pos ⟨hx.le, h2⟩, if_pos h2]; ring
      · rw [if_neg (fun h => h2 h.2), if_neg h2]; ring
    · refine ⟨fun _ => 0, contDiff_const, fun x hx => ?_⟩
      rw [basis_zero, rk_high (r := j) h, rk_high (r := j + 1) (by omega),
        if_neg (by rintro ⟨h1, h2⟩; linarith)]
      simp
  | succ d ih =>
    intro j
    obtain ⟨q1, hq1, e1⟩ := ih j
    obtain ⟨q2, hq2, e2⟩ := ih (j + 1)
    refine ⟨fun x => (x - radialKnot j) / (radialKnot (j + d + 1) - radialKnot j) * q1 x +
      (radialKnot (j + d + 2) - x) / (radialKnot (j + d + 2) - radialKnot (j + 1)) * q2 x, ?_,
      fun x hx => ?_⟩
    · exact (((contDiff_id.sub contDiff_const).div_const _).mul hq1).add
        (((contDiff_const.sub contDiff_id).div_const _).mul hq2)
    · rw [basis_succ, e1 x hx, e2 x hx]
      beta_reduce
      ring

/-! ## The blended radial functions -/

lemma contDiff_one_sub_rise (hR : RadialKnotsData) :
    ContDiff ℝ 1 (fun x => 1 - rise (bx 167) (bx 174) x) :=
  contDiff_const.sub ((contDiff_rise (bx_167_lt hR)).of_le (by exact_mod_cast (show (1 : ℕ) ≤ 2 by norm_num)))

/-- **(1 − χ) R_j is C¹ on the line for every radial index j ≥ 2.** -/
lemma blend_c1 (hR : RadialKnotsData) {j : ℕ} (hj : 2 ≤ j) :
    ContDiff ℝ 1 (fun x => (1 - rise (bx 167) (bx 174) x) * basis radialKnot x 12 j) := by
  have h34 : bx 173 < bx 174 := hR 173 (by norm_num)
  have h67 := bx_167_lt hR
  have hχ := contDiff_one_sub_rise hR
  obtain ⟨g, hg, eg⟩ := left_final hR hj
  obtain ⟨q, hq, eq⟩ := right_rep hR 12 j
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx1 : x < bx 1
  · refine (hχ.mul ((contDiff_pp_sub' (bx 0)).mul hg)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx1] with y hy
    rw [eg y hy]
  by_cases hx2 : bx 173 < x
  · refine (hχ.mul hq).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx2] with y hy
    rw [eq y hy]
    by_cases h : y < bx 174
    · rw [if_pos h]; ring
    · rw [if_neg h, rise_high (by linarith) (not_lt.1 h)]; ring
  · have h01 : bx 0 < bx 1 := hR 0 (by norm_num)
    have hU : Ioo (bx 0) (bx 174) ∈ 𝓝 x :=
      Ioo_mem_nhds (by linarith [not_lt.1 hx1]) (by linarith [not_lt.1 hx2])
    exact (hχ.contDiffOn.mul (radial_c1 hR j)).contDiffAt hU

/-! ## The matched stream -/

/-- **The matched polar stream is C¹ on ℝ²**, given the knot data. -/
theorem matched_contDiff (hR : RadialKnotsData) (hA : ∀ i, 2 ≤ i → i < 186 → AngularKnotsData i)
    (l : ℝ) : ContDiff ℝ 1 (fun q : ℝ × ℝ => matched l q.1 q.2) := by
  have hχ := contDiff_one_sub_rise hR
  have e : (fun q : ℝ × ℝ => matched l q.1 q.2) = fun q =>
      (∑ i ∈ Finset.Ico (2 : ℕ) 186, (1 - rise (bx 167) (bx 174) q.1) * basis radialKnot q.1 12 i *
        ∑ j ∈ Finset.range (spans i), folded l i j * angularBasis i j q.2) -
      (1 - rise (bx 167) (bx 174) q.1) * ((1 + 2 * q.1) * Real.exp (-q.1) * Real.sin q.2) +
      rise (bx 167) (bx 174) q.1 * exterior l q.1 q.2 := by
    funext q
    simp only [matched, interior]
    rw [mul_sub, Finset.mul_sum]
    simp only [mul_assoc]
  rw [e]
  refine ((ContDiff.sum fun i hi => ?_).sub ?_).add ?_
  · have hi' := Finset.mem_Ico.1 hi
    exact ((blend_c1 hR hi'.1).comp contDiff_fst).mul (ContDiff.sum fun j hj => contDiff_const.mul
      ((angularBasis_c1 (hA i hi'.1 hi'.2) (Finset.mem_range.1 hj)).comp contDiff_snd))
  · exact (hχ.comp contDiff_fst).mul (((contDiff_const.add (contDiff_const.mul contDiff_fst)).mul
      contDiff_fst.neg.exp).mul (Real.contDiff_sin.comp contDiff_snd))
  · exact (((contDiff_rise (bx_167_lt hR)).of_le (by exact_mod_cast (show (1 : ℕ) ≤ 2 by norm_num))).comp
      contDiff_fst).mul ((contDiff_exterior l).of_le (by exact_mod_cast (show (1 : ℕ) ≤ 2 by norm_num)))

/-! ## The wall -/

lemma radial_wall (hR : RadialKnotsData) {j : ℕ} (hj : 2 ≤ j) :
    basis radialKnot (bx 0) 12 j = 0 ∧ HasDerivAt (fun x => basis radialKnot x 12 j) 0 (bx 0) := by
  have h01 : bx 0 < bx 1 := hR 0 (by norm_num)
  obtain ⟨g, hg, eg⟩ := left_final hR hj
  have hpp : HasDerivAt (fun x : ℝ => pp (x - bx 0)) 0 (bx 0) := by
    have h := HasDerivAt.comp_sub_const (bx 0) (bx 0) (hasDerivAt_posPow 0 (bx 0 - bx 0))
    simp only [sub_self, max_self, zero_add, pow_one, mul_zero, Nat.cast_zero] at h
    exact h
  constructor
  · rw [eg _ h01, sub_self, pp_of_nonpos le_rfl, zero_mul]
  · have h := hpp.mul ((hg.differentiable (by simp) (bx 0)).hasDerivAt)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds h01] with y hy
      exact eg y hy
    · rw [sub_self, pp_of_nonpos le_rfl]
      ring

/-- **No-slip value at the wall**: matched l 0 θ = −sin θ. -/
theorem matched_wall (hR : RadialKnotsData) (hW : WallKnotData) (l θ : ℝ) :
    matched l 0 θ = -Real.sin θ := by
  have hW' : bx 0 = 0 := hW
  have h0 : (0 : ℝ) ≤ bx 167 := hW' ▸ bx_mono hR (by norm_num) (by norm_num)
  have hz : ∀ i ∈ Finset.Ico (2 : ℕ) 186, basis radialKnot 0 12 i = 0 := fun i hi => by
    have := (radial_wall hR (Finset.mem_Ico.1 hi).1).1
    rwa [hW'] at this
  simp only [matched, interior]
  rw [rise_low h0, Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]]
  simp

/-- **No-slip derivative at the wall**: ∂_ξ matched (0, θ) = −sin θ. -/
theorem matched_wall_deriv (hR : RadialKnotsData) (hW : WallKnotData) (l θ : ℝ) :
    HasDerivAt (fun ξ => matched l ξ θ) (-Real.sin θ) 0 := by
  have hW' : bx 0 = 0 := hW
  have h0 : (0 : ℝ) < bx 167 :=
    hW' ▸ (hR 0 (by norm_num)).trans_le (bx_mono hR (by norm_num) (by norm_num))
  have hs : HasDerivAt (fun ξ => ∑ i ∈ Finset.Ico (2 : ℕ) 186, basis radialKnot ξ 12 i *
      ∑ j ∈ Finset.range (spans i), folded l i j * angularBasis i j θ)
      (∑ i ∈ Finset.Ico (2 : ℕ) 186, 0 * ∑ j ∈ Finset.range (spans i), folded l i j * angularBasis i j θ) 0 := by
    apply HasDerivAt.fun_sum
    intro i hi
    have := (radial_wall hR (Finset.mem_Ico.1 hi).1).2
    rw [hW'] at this
    exact this.mul_const _
  have h1 : HasDerivAt (fun ξ : ℝ => 1 + 2 * ξ) 2 0 := by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).const_mul (2 : ℝ)).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun ξ : ℝ => Real.exp (-ξ)) (-1) 0 := by
    simpa using (hasDerivAt_neg (x := (0 : ℝ))).exp
  have hw := (h1.mul h2).mul_const (Real.sin θ)
  refine ((hs.sub hw).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Iio_mem_nhds h0] with y hy
    simp only [matched, interior, Pi.mul_apply, Pi.sub_apply]
    rw [rise_low hy.le]
    ring
  · simp only [zero_mul, Finset.sum_const_zero, neg_zero, Real.exp_zero, mul_zero, add_zero, mul_one]
    ring

end Karman.Wake.Base

#print axioms Karman.Wake.Base.blend_c1
#print axioms Karman.Wake.Base.matched_contDiff
#print axioms Karman.Wake.Base.matched_wall
#print axioms Karman.Wake.Base.matched_wall_deriv
