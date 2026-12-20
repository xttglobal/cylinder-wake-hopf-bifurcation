import Karman.BaseFlow
import Karman.BaseBoundCalc

/-! # The matched perturbation stream p(ξ, θ) is `Tame 1`

For every real l, off finitely many lines ξ = const and θ = const of the half strip 0 < ξ, 0 < θ < π,
`Base.matched l` is differentiable with ‖Dp(ξ, θ)‖ ≤ C e^ξ (`matched_tame`). The lines are the radial and
angular spline knots and the break points of the two `rise` cutoffs that act on ξ or θ alone; the cutoff
`rise 7 9` acting on v = bθ/t is continuously differentiable (`hasDerivAt_rise_lo`, `hasDerivAt_rise_hi`),
so it adds no seam. Exponents: t = e^{−ξ/2} is `Tame (−1/2)`, ξ is `Tame 1`, y = √l θ/(2t) and
v = bθ/t are `Tame (1/2)`; every term of `exterior` is `Tame 1` or better.
-/

noncomputable section
namespace Karman.Wake.Base
open Real Filter Set Karman.Wake.BaseBound
open scoped Topology

open private basis radialKnot reflectedKnot angularBasis from Karman.BaseFlow
open private erf erfc elementary harmonic polynomialPacket adjusted raw amplitude phase
  from Karman.BaseExterior

/-! ## The quintic transition -/

/-- The quintic of `rise` and its derivative. -/
def q5 (z : ℝ) : ℝ := 10 * z ^ 3 - 15 * z ^ 4 + 6 * z ^ 5
def q5' (z : ℝ) : ℝ := 30 * z ^ 2 - 60 * z ^ 3 + 30 * z ^ 4

lemma hasDerivAt_q5 (z : ℝ) : HasDerivAt q5 (q5' z) z := by
  have h3 : HasDerivAt (fun y : ℝ => 10 * y ^ 3) (10 * (3 * z ^ 2)) z := by
    simpa using (hasDerivAt_pow 3 z).const_mul 10
  have h4 : HasDerivAt (fun y : ℝ => 15 * y ^ 4) (15 * (4 * z ^ 3)) z := by
    simpa using (hasDerivAt_pow 4 z).const_mul 15
  have h5 : HasDerivAt (fun y : ℝ => 6 * y ^ 5) (6 * (5 * z ^ 4)) z := by
    simpa using (hasDerivAt_pow 5 z).const_mul 6
  have h : HasDerivAt (fun y : ℝ => 10 * y ^ 3 - 15 * y ^ 4 + 6 * y ^ 5)
      (10 * (3 * z ^ 2) - 15 * (4 * z ^ 3) + 6 * (5 * z ^ 4)) z := (h3.sub h4).add h5
  have e : q5' z = 10 * (3 * z ^ 2) - 15 * (4 * z ^ 3) + 6 * (5 * z ^ 4) := by
    unfold q5'; ring
  rw [e]
  exact h

lemma abs_q5_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : |q5 z| ≤ 31 := by
  have a3 : z ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have a4 : z ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have a5 : z ^ 5 ≤ 1 := pow_le_one₀ h0 h1
  have b3 : 0 ≤ z ^ 3 := by positivity
  have b4 : 0 ≤ z ^ 4 := by positivity
  have b5 : 0 ≤ z ^ 5 := by positivity
  rw [q5, abs_le]; constructor <;> linarith

lemma abs_q5'_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : |q5' z| ≤ 120 := by
  have a2 : z ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have a3 : z ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have a4 : z ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have b2 : 0 ≤ z ^ 2 := by positivity
  have b3 : 0 ≤ z ^ 3 := by positivity
  have b4 : 0 ≤ z ^ 4 := by positivity
  rw [q5', abs_le]; constructor <;> linarith

lemma rise_low {lo hi x : ℝ} (h : x ≤ lo) : rise lo hi x = 0 := by
  simp [rise, h]

lemma rise_high {lo hi x : ℝ} (h1 : lo < x) (h2 : hi ≤ x) : rise lo hi x = 1 := by
  simp [rise, not_le.2 h1, h2]

lemma rise_mid {lo hi x : ℝ} (h1 : lo < x) (h2 : x < hi) :
    rise lo hi x = q5 ((x - lo) / (hi - lo)) := by
  simp [rise, not_le.2 h1, not_le.2 h2, q5]

lemma abs_rise_le (lo hi x : ℝ) : |rise lo hi x| ≤ 31 := by
  by_cases h1 : x ≤ lo
  · rw [rise_low h1]; norm_num
  by_cases h2 : hi ≤ x
  · rw [rise_high (not_le.1 h1) h2]; norm_num
  rw [rise_mid (not_le.1 h1) (not_le.1 h2)]
  have hd : 0 < hi - lo := by linarith [not_le.1 h1, not_le.1 h2]
  exact abs_q5_le (div_nonneg (by linarith [not_le.1 h1]) hd.le)
    ((div_le_one hd).2 (by linarith [not_le.1 h2]))

lemma hasDerivAt_q5_affine (lo hi x : ℝ) :
    HasDerivAt (fun y => q5 ((y - lo) / (hi - lo))) (q5' ((x - lo) / (hi - lo)) * (1 / (hi - lo))) x := by
  have h : HasDerivAt (fun y => (y - lo) / (hi - lo)) (1 / (hi - lo)) x :=
    ((hasDerivAt_id x).sub_const lo).div_const (hi - lo)
  exact (hasDerivAt_q5 ((x - lo) / (hi - lo))).comp x h

/-- Off its two break points, `rise lo hi` is differentiable with |rise'| ≤ 120/|hi − lo|. -/
lemma rise_pw (lo hi x : ℝ) (h1 : x ≠ lo) (h2 : x ≠ hi) :
    DifferentiableAt ℝ (rise lo hi) x ∧ |deriv (rise lo hi) x| ≤ 120 / |hi - lo| := by
  rcases lt_or_gt_of_ne h1 with hl | hl
  · have e : rise lo hi =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds hl] with y hy
      exact rise_low hy.le
    refine ⟨(differentiableAt_const _).congr_of_eventuallyEq e, ?_⟩
    rw [e.deriv_eq, deriv_const, abs_zero]; positivity
  rcases lt_or_gt_of_ne h2 with hh | hh
  · have e : rise lo hi =ᶠ[𝓝 x] fun y => q5 ((y - lo) / (hi - lo)) := by
      filter_upwards [eventually_gt_nhds hl, eventually_lt_nhds hh] with y hy1 hy2
      exact rise_mid hy1 hy2
    have hd := hasDerivAt_q5_affine lo hi x
    refine ⟨(hd.differentiableAt).congr_of_eventuallyEq e, ?_⟩
    have hpos : 0 < hi - lo := by linarith
    rw [e.deriv_eq, hd.deriv, abs_mul, abs_of_pos hpos, abs_of_pos (by positivity : 0 < 1 / (hi - lo))]
    have := abs_q5'_le (z := (x - lo) / (hi - lo)) (div_nonneg (by linarith) hpos.le)
      ((div_le_one hpos).2 (by linarith))
    rw [div_eq_mul_one_div 120]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · have e : rise lo hi =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [eventually_gt_nhds hl, eventually_gt_nhds hh] with y hy1 hy2
      exact rise_high hy1 hy2.le
    refine ⟨(differentiableAt_const _).congr_of_eventuallyEq e, ?_⟩
    rw [e.deriv_eq, deriv_const, abs_zero]; positivity

lemma pw_rise (lo hi : ℝ) : Pw1 (rise lo hi) :=
  ⟨{lo, hi}, 31 + 120 / |hi - lo|, by positivity, fun x _ hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨d, D⟩ := rise_pw lo hi x hx.1 hx.2
    exact ⟨d, (abs_rise_le lo hi x).trans (by linarith [(by positivity : (0:ℝ) ≤ 120 / |hi - lo|)]),
      D.trans (by linarith)⟩⟩

lemma hasDerivAt_rise_lo {lo hi : ℝ} (h : lo < hi) : HasDerivAt (rise lo hi) 0 lo := by
  have h1 : HasDerivWithinAt (rise lo hi) 0 (Iic lo) lo :=
    (hasDerivWithinAt_const lo _ (0 : ℝ)).congr (fun y hy => rise_low hy) (rise_low le_rfl)
  have hq : HasDerivAt (fun y => q5 ((y - lo) / (hi - lo))) 0 lo := by
    simpa [q5'] using hasDerivAt_q5_affine lo hi lo
  have h2 : HasDerivWithinAt (rise lo hi) 0 (Ici lo) lo := by
    refine hq.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [rise_low le_rfl, q5])
    have : Iio hi ∈ 𝓝[Ici lo] lo := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)
    filter_upwards [self_mem_nhdsWithin, this] with y hy1 hy2
    rcases eq_or_lt_of_le (show lo ≤ y from hy1) with rfl | h'
    · simp [rise_low le_rfl, q5]
    · exact rise_mid h' hy2
  have := h1.union h2
  rw [Iic_union_Ici] at this
  exact hasDerivWithinAt_univ.1 this

lemma hasDerivAt_rise_hi {lo hi : ℝ} (h : lo < hi) : HasDerivAt (rise lo hi) 0 hi := by
  have h2 : HasDerivWithinAt (rise lo hi) 0 (Ici hi) hi :=
    (hasDerivWithinAt_const hi _ (1 : ℝ)).congr (fun y hy => rise_high (lt_of_lt_of_le h hy) hy)
      (rise_high h le_rfl)
  have hne : hi - lo ≠ 0 := by linarith
  have hq : HasDerivAt (fun y => q5 ((y - lo) / (hi - lo))) 0 hi := by
    have := hasDerivAt_q5_affine lo hi hi
    rw [div_self hne] at this
    convert this using 1
    norm_num [q5']
  have h1 : HasDerivWithinAt (rise lo hi) 0 (Iic hi) hi := by
    refine hq.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · have : Ioi lo ∈ 𝓝[Iic hi] hi := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)
      filter_upwards [self_mem_nhdsWithin, this] with y hy1 hy2
      rcases eq_or_lt_of_le (show y ≤ hi from hy1) with rfl | h'
      · rw [rise_high hy2 le_rfl, div_self hne]; simp [q5]; norm_num
      · exact rise_mid hy2 h'
    · rw [rise_high h le_rfl, div_self hne]; simp [q5]; norm_num
  have := h1.union h2
  rw [Iic_union_Ici] at this
  exact hasDerivWithinAt_univ.1 this

/-- `rise 7 9` is differentiable everywhere with |rise'| ≤ 60, and is 1 with derivative 0 from 9 on. -/
lemma rise79 (v : ℝ) : DifferentiableAt ℝ (rise 7 9) v ∧ |deriv (rise 7 9) v| ≤ 60 ∧
    (9 ≤ v → rise 7 9 v = 1 ∧ deriv (rise 7 9) v = 0) := by
  have h79 : (7 : ℝ) < 9 := by norm_num
  have hend : 9 ≤ v → rise 7 9 v = 1 ∧ deriv (rise 7 9) v = 0 := fun hv => by
    refine ⟨rise_high (by linarith) hv, ?_⟩
    rcases eq_or_lt_of_le hv with rfl | hv'
    · exact (hasDerivAt_rise_hi h79).deriv
    · have e : rise 7 9 =ᶠ[𝓝 v] fun _ => 1 := by
        filter_upwards [eventually_gt_nhds hv'] with y hy
        exact rise_high (by linarith) hy.le
      rw [e.deriv_eq, deriv_const]
  by_cases h7 : v = 7
  · subst h7
    exact ⟨(hasDerivAt_rise_lo h79).differentiableAt, by
      rw [(hasDerivAt_rise_lo h79).deriv]; norm_num, hend⟩
  by_cases h9 : v = 9
  · subst h9
    exact ⟨(hasDerivAt_rise_hi h79).differentiableAt, by
      rw [(hasDerivAt_rise_hi h79).deriv]; norm_num, hend⟩
  obtain ⟨d, D⟩ := rise_pw 7 9 v h7 h9
  refine ⟨d, D.trans (by norm_num), hend⟩

/-! ## Splines -/

lemma basis_zero (knot : ℕ → ℝ) (x : ℝ) (i : ℕ) :
    basis knot x 0 i = if knot i ≤ x ∧ x < knot (i + 1) then 1 else 0 := rfl

lemma basis_succ (knot : ℕ → ℝ) (x : ℝ) (d i : ℕ) :
    basis knot x (d + 1) i =
      (x - knot i) / (knot (i + d + 1) - knot i) * basis knot x d i +
      (knot (i + d + 2) - x) / (knot (i + d + 2) - knot (i + 1)) * basis knot x d (i + 1) := rfl

lemma eventually_le_iff_of_ne {c a x : ℝ} (hc : 0 < c) (h : c * x ≠ a) :
    ∀ᶠ y in 𝓝 x, (a ≤ c * y ↔ a ≤ c * x) := by
  have hcont : Continuous fun y : ℝ => c * y := continuous_const.mul continuous_id
  rcases lt_or_gt_of_ne h with h' | h'
  · filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h'] with y hy
    exact ⟨fun h2 => absurd h2 (not_le.2 hy), fun h2 => absurd h2 (not_le.2 h')⟩
  · filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt h'] with y hy
    exact ⟨fun _ => h'.le, fun _ => hy.le⟩

lemma eventually_lt_iff_of_ne {c a x : ℝ} (hc : 0 < c) (h : c * x ≠ a) :
    ∀ᶠ y in 𝓝 x, (c * y < a ↔ c * x < a) := by
  filter_upwards [eventually_le_iff_of_ne hc h] with y hy
  rw [← not_le, hy, not_le]

lemma spl_basis_zero (knot : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (i : ℕ) :
    Spl (fun x => basis knot (c * x) 0 i) := by
  refine ⟨{knot i / c, knot (i + 1) / c}, 1, (|knot i| + |knot (i + 1)|) / c + 1, zero_le_one,
    fun x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have h1 : c * x ≠ knot i := fun h => hx.1 (by field_simp; linarith)
    have h2 : c * x ≠ knot (i + 1) := fun h => hx.2 (by field_simp; linarith)
    have e : (fun x => basis knot (c * x) 0 i) =ᶠ[𝓝 x] fun _ => basis knot (c * x) 0 i := by
      filter_upwards [eventually_le_iff_of_ne hc h1, eventually_lt_iff_of_ne hc h2] with y hy1 hy2
      simp only [basis_zero, hy1, hy2]
    refine ⟨(differentiableAt_const _).congr_of_eventuallyEq e, ?_⟩
    rw [e.deriv_eq, deriv_const, abs_zero]; exact zero_le_one
  · show |basis knot (c * x) 0 i| ≤ 1
    rw [basis_zero]; split_ifs <;> norm_num
  · have hR : ∀ᶠ y in 𝓝 x, (|knot i| + |knot (i + 1)|) / c + 1 < |y| :=
      continuous_abs.continuousAt.eventually (lt_mem_nhds hx)
    · filter_upwards [hR] with y hy
      rw [basis_zero, if_neg]
      rintro ⟨h1, h2⟩
      have hy' : |knot i| + |knot (i + 1)| + c < c * |y| := by
        have := mul_lt_mul_of_pos_left hy hc
        rw [mul_add, mul_div_cancel₀ _ hc.ne', mul_one] at this
        exact this
      have habs : |c * y| ≤ |knot i| + |knot (i + 1)| := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (knot i), abs_nonneg (knot (i + 1))]
        · linarith [le_abs_self (knot (i + 1)), abs_nonneg (knot i)]
      rw [abs_mul, abs_of_pos hc] at habs
      linarith

lemma spl_basis (knot : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (d : ℕ) :
    ∀ i, Spl (fun x => basis knot (c * x) d i) := by
  induction d with
  | zero => exact spl_basis_zero knot hc
  | succ d ih =>
    intro i
    refine ((ih i).affine_mul (c / (knot (i + d + 1) - knot i)) (-knot i / (knot (i + d + 1) - knot i))
      |>.add ((ih (i + 1)).affine_mul (-c / (knot (i + d + 2) - knot (i + 1)))
        (knot (i + d + 2) / (knot (i + d + 2) - knot (i + 1))))).congr fun x => ?_
    rw [basis_succ]
    ring

lemma spl_radial (i : ℕ) : Spl (fun ξ => basis radialKnot ξ 12 i) :=
  (spl_basis radialKnot one_pos 12 i).congr fun x => by rw [one_mul]

lemma spl_angular (i j : ℕ) : Spl (fun θ => angularBasis i j θ) := by
  have hB : ∀ m, Spl (fun θ => basis (reflectedKnot i) (11 * θ / π) 12 m) := fun m =>
    (spl_basis (reflectedKnot i) (by positivity : (0 : ℝ) < 11 / π) 12 m).congr fun x => by
      congr 1; ring
  unfold angularBasis
  dsimp only
  by_cases h1 : j < 6
  · simp only [h1, if_true]; exact (hB _).sub (hB _)
  · by_cases h2 : j < spans i - 6
    · simp only [h1, h2, if_true, if_false]; exact hB _
    · simp only [h1, h2, if_false]; exact (hB _).sub (hB _)

/-! ## The interior spline stream -/

lemma tame_t : Tame (-1 / 2) (fun q : ℝ × ℝ => exp (-q.1 / 2)) :=
  (Tame.expFst (-1 / 2)).congr fun q _ => by congr 1; ring

lemma interior_tame (l : ℝ) : Tame 1 (fun q : ℝ × ℝ => interior l q.1 q.2) := by
  have hs : Tame 0 (fun q : ℝ × ℝ => ∑ i ∈ Finset.Ico (2 : ℕ) 186,
      basis radialKnot q.1 12 i * ∑ j ∈ Finset.range (spans i), folded l i j * angularBasis i j q.2) :=
    Tame.sum _ fun i _ => Tame.of_eq (add_zero 0) ((Tame.pw_fst (spl_radial i).toPw1).mul
      (Tame.sum _ fun j _ => (Tame.pw_snd (spl_angular i j).toPw1).const_mul _))
  have h1 : Tame 1 (fun q : ℝ × ℝ => 1 + 2 * q.1) :=
    ((Tame.const (1 : ℝ)).mono zero_le_one).add (Tame.fst.const_mul 2)
  have h2 : Tame (-1) (fun q : ℝ × ℝ => exp (-q.1)) :=
    (Tame.expFst (-1)).congr fun q _ => by rw [neg_one_mul]
  have h3 : Tame 0 (fun q : ℝ × ℝ => sin q.2) :=
    Tame.comp good_sin le_rfl Tame.snd fun q hq => hq.2.1.le
  have hw : Tame 1 (fun q : ℝ × ℝ => (1 + 2 * q.1) * exp (-q.1) * sin q.2) :=
    (Tame.of_eq (by norm_num) ((h1.mul h2).mul h3)).mono zero_le_one
  exact ((hs.mono zero_le_one).sub hw).congr fun q _ => rfl

/-! ## The exterior stream -/

lemma hasDerivAt_erfInt (y : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, exp (-(s ^ 2))) (exp (-(y ^ 2))) y :=
  ((continuous_exp.comp (continuous_pow 2).neg).integral_hasStrictDerivAt 0 y).hasDerivAt

lemma erfInt_bound {y : ℝ} (hy : 0 ≤ y) : |∫ s in (0 : ℝ)..y, exp (-(s ^ 2))| ≤ √π := by
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..y, exp (-(s ^ 2)) :=
    intervalIntegral.integral_nonneg hy fun s _ => (exp_pos _).le
  rw [abs_of_nonneg hnn, intervalIntegral.integral_of_le hy]
  have hi : MeasureTheory.Integrable (fun s : ℝ => exp (-(s ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have := MeasureTheory.setIntegral_le_integral (s := Ioc 0 y) hi
    (Eventually.of_forall fun s => (exp_pos _).le)
  have hg : ∫ s : ℝ, exp (-(s ^ 2)) = √π := by simpa using integral_gaussian 1
  linarith

lemma good_erf : Good1 erf := by
  have hd : ∀ y, HasDerivAt erf (2 / √π * exp (-(y ^ 2))) y := fun y =>
    (hasDerivAt_erfInt y).const_mul (2 / √π)
  have hpi : 0 < √π := sqrt_pos.2 pi_pos
  refine ⟨2 / √π * √π + 2 / √π, by positivity, fun y hy => ⟨(hd y).differentiableAt, ?_, ?_⟩⟩
  · show |2 / √π * (∫ s in (0 : ℝ)..y, exp (-(s ^ 2)))| ≤ _
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / √π)]
    have := mul_le_mul_of_nonneg_left (erfInt_bound hy) (by positivity : 0 ≤ 2 / √π)
    linarith [(by positivity : 0 ≤ 2 / √π)]
  · rw [(hd y).deriv, abs_mul, abs_of_pos (by positivity : 0 < 2 / √π), abs_of_pos (exp_pos _)]
    have : exp (-(y ^ 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg y])
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 / √π)
    nlinarith [(by positivity : 0 ≤ 2 / √π * √π)]

lemma good_erfc : Good1 erfc := (Good1.const 1).sub good_erf

lemma Tame.comp_snd {F : ℝ → ℝ} (hF : Good1 F) : Tame 0 (fun q : ℝ × ℝ => F q.2) :=
  Tame.comp hF le_rfl Tame.snd fun q hq => hq.2.1.le

/-- y = √l θ/(2t), t = e^{−ξ/2}. -/
lemma tame_y (l : ℝ) : Tame (1 / 2) (fun q : ℝ × ℝ => √l * q.2 / (2 * exp (-q.1 / 2))) := by
  have : Tame (1 / 2) (fun q : ℝ × ℝ => √l / 2 * q.2 * exp (1 / 2 * q.1)) :=
    Tame.of_eq (by norm_num) ((Tame.snd.const_mul (√l / 2)).mul (Tame.expFst (1 / 2)))
  refine Tame.congr (fun q _ => ?_) this
  have : exp (1 / 2 * q.1) = (exp (-q.1 / 2))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [this]
  field_simp

lemma tame_y_nonneg (l : ℝ) : ∀ q ∈ strip, 0 ≤ √l * q.2 / (2 * exp (-q.1 / 2)) :=
  fun q hq => div_nonneg (mul_nonneg (sqrt_nonneg l) hq.2.1.le) (by positivity)

lemma elementary_tame (l : ℝ) :
    Tame 1 (fun q : ℝ × ℝ => elementary l q.1 q.2 (exp (-q.1 / 2))) := by
  have g0 : Good1 (fun y => -flux l * erfc y / (2 * l)) :=
    (good_erfc.const_mul (-flux l)).div_const _
  have g1 : Good1 (fun y => amplitude l * (√(π / 2) * erfc (√2 * y) +
      √π / 2 * exp (-(y ^ 2)) * erf y)) :=
    ((((good_erfc.comp_mul (sqrt_nonneg 2)).const_mul _).add
      ((good_gauss.const_mul _).mul good_erf))).const_mul _
  have g2 : Good1 (fun y => slope l * y * exp (-(y ^ 2))) :=
    (good_xgauss.const_mul (slope l)).congr fun y => by ring
  have hy := tame_y l
  have hpos := tame_y_nonneg l
  have T0 := Tame.comp g0 (by norm_num) hy hpos
  have T1 := Tame.comp g1 (by norm_num) hy hpos
  have T2 := Tame.comp g2 (by norm_num) hy hpos
  have hc : Tame 0 (fun q : ℝ × ℝ => 1 - rise (π / 4) (π / 2) q.2) :=
    (Tame.const (1 : ℝ)).sub (Tame.pw_snd (pw_rise _ _))
  have A1 := (tame_t.mul T1).mono (show (-1 / 2 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num)
  have A2 := (((tame_t.pow 2).mul Tame.fst).mul T2).mono
      (show ((2 : ℕ) : ℝ) * (-1 / 2) + 1 + 1 / 2 ≤ 1 / 2 by norm_num)
  have hsum := (T0.add A1).add A2
  exact ((Tame.of_eq (zero_add _) (hc.mul hsum)).mono (by norm_num)).congr fun q _ => rfl

lemma polyContDiff (p : Polynomial ℝ) : ContDiff ℝ 1 (fun x => p.eval x) := by
  have : (fun x => p.eval x) = fun x => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i :=
    funext fun x => Polynomial.eval_eq_sum_range x
  rw [this]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

lemma contDiff_adjusted (l : ℝ) (j k : ℕ) : ContDiff ℝ 1 (fun v => adjusted l v j k) := by
  unfold adjusted raw
  dsimp only
  by_cases hj : j ≤ 6
  · simp only [hj, if_true]
    refine ContDiff.add (ContDiff.sum fun n _ => contDiff_const.mul
      ((polyContDiff _).comp (by fun_prop))) (by fun_prop)
  · simp only [hj, if_false]
    fun_prop

/-- (1 − rise 7 9 v)·adjusted(v): continuously differentiable, zero for v > 9. -/
lemma good_packet (l : ℝ) (j k : ℕ) : Good1 (fun v => (1 - rise 7 9 v) * adjusted l v j k) := by
  have hA : ContDiff ℝ 1 (fun v => adjusted l v j k) := contDiff_adjusted l j k
  have hAd : Differentiable ℝ (fun v => adjusted l v j k) := hA.differentiable one_ne_zero
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 9)).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 9)).exists_bound_of_continuousOn
    (hA.continuous_deriv le_rfl).continuousOn
  have hM : 0 ≤ max (max M1 M2) 0 := le_max_right _ _
  refine ⟨92 * max (max M1 M2) 0, by positivity, fun v hv => ?_⟩
  obtain ⟨dR, DR, hR9⟩ := rise79 v
  have hd : HasDerivAt (fun v => (1 - rise 7 9 v) * adjusted l v j k)
      ((0 - deriv (rise 7 9) v) * adjusted l v j k +
        (1 - rise 7 9 v) * deriv (fun v => adjusted l v j k) v) v :=
    ((hasDerivAt_const v 1).sub dR.hasDerivAt).mul (hAd v).hasDerivAt
  have b1 : |1 - rise 7 9 v| ≤ 32 := (abs_sub _ _).trans (by
    rw [abs_one]; linarith [abs_rise_le 7 9 v])
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · show |(1 - rise 7 9 v) * adjusted l v j k| ≤ _
    by_cases h9 : v ≤ 9
    · have a1 := hM1 v ⟨hv, h9⟩
      rw [Real.norm_eq_abs] at a1
      have a1' : |adjusted l v j k| ≤ max (max M1 M2) 0 :=
        a1.trans ((le_max_left _ _).trans (le_max_left _ _))
      rw [abs_mul]
      have := mul_le_mul b1 a1' (abs_nonneg _) (by norm_num)
      linarith
    · rw [(hR9 (not_le.1 h9).le).1, sub_self, zero_mul, abs_zero]; positivity
  · rw [hd.deriv]
    by_cases h9 : v ≤ 9
    · have a1 := hM1 v ⟨hv, h9⟩
      have a2 := hM2 v ⟨hv, h9⟩
      rw [Real.norm_eq_abs] at a1 a2
      have a1' : |adjusted l v j k| ≤ max (max M1 M2) 0 :=
        a1.trans ((le_max_left _ _).trans (le_max_left _ _))
      have a2' : |deriv (fun v => adjusted l v j k) v| ≤ max (max M1 M2) 0 :=
        a2.trans ((le_max_right _ _).trans (le_max_left _ _))
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, zero_sub, abs_neg]
      have u1 := mul_le_mul DR a1' (abs_nonneg _) (by norm_num)
      have u2 := mul_le_mul b1 a2' (abs_nonneg _) (by norm_num)
      linarith
    · obtain ⟨e1, e2⟩ := hR9 (not_le.1 h9).le
      rw [e1, e2]; simp only [sub_self, zero_mul, add_zero, abs_zero]; positivity

open private b from Karman.BaseExterior in
/-- v = bθ/t. -/
lemma tame_v : Tame (1 / 2) (fun q : ℝ × ℝ => b * q.2 / exp (-q.1 / 2)) := by
  have : Tame (1 / 2) (fun q : ℝ × ℝ => b * q.2 * exp (1 / 2 * q.1)) :=
    Tame.of_eq (by norm_num) ((Tame.snd.const_mul b).mul (Tame.expFst (1 / 2)))
  refine Tame.congr (fun q _ => ?_) this
  have : exp (1 / 2 * q.1) = (exp (-q.1 / 2))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [this, ← div_eq_mul_inv]

open private b from Karman.BaseExterior in
lemma tame_v_nonneg : ∀ q ∈ strip, 0 ≤ b * q.2 / exp (-q.1 / 2) :=
  fun q hq => div_nonneg (mul_nonneg (by show (0 : ℝ) ≤ 12 / 5; norm_num) hq.2.1.le) (exp_pos _).le

open private b from Karman.BaseExterior in
lemma packet_tame (l : ℝ) :
    Tame 1 (fun q : ℝ × ℝ => polynomialPacket l q.1 q.2 (exp (-q.1 / 2))) := by
  have key : Tame 1 (fun q : ℝ × ℝ => ∑ j ∈ Finset.Ico (2 : ℕ) 9,
      ∑ k ∈ Finset.range ((if j ≤ 6 then j / 2 else (j - 2) / 2) + 1),
        exp (-q.1 / 2) ^ j * (if j = 2 ∧ k = 1 then 0 else
          q.1 ^ k * ((1 - rise 7 9 (b * q.2 / exp (-q.1 / 2))) *
            adjusted l (b * q.2 / exp (-q.1 / 2)) j k))) := by
    refine Tame.sum _ fun j _ => Tame.sum _ fun k hk => ?_
    have hk' : 2 * k ≤ j := by
      rw [Finset.mem_range] at hk
      split_ifs at hk <;> omega
    have hkr : (k : ℝ) ≤ j / 2 := by
      have : ((2 * k : ℕ) : ℝ) ≤ j := by exact_mod_cast hk'
      push_cast at this; linarith
    refine Tame.mono ?_ ((tame_t.pow j).mul (Tame.ite_zero _ fun _ =>
      (Tame.fst.pow k).mul (Tame.comp (good_packet l j k) (by norm_num) tame_v tame_v_nonneg)))
    linarith
  refine key.congr fun q _ => ?_
  unfold polynomialPacket
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

lemma harmonic_tame (l : ℝ) :
    Tame 1 (fun q : ℝ × ℝ => harmonic l q.1 q.2 (exp (-q.1 / 2))) := by
  have h0 : Tame 1 (fun q : ℝ × ℝ => flux l * (1 - q.2 / π) / (2 * l)) :=
    ((((Tame.const (1 : ℝ)).sub (Tame.snd.div_const π)).const_mul (flux l)).div_const _).mono
      zero_le_one
  have h1 : Tame 1 (fun q : ℝ × ℝ => exp (-q.1 / 2) *
      (-amplitude l * √(π / 2) * cos (q.2 / 2))) :=
    (tame_t.mul ((Tame.comp_snd (good_cos 2)).const_mul _)).mono (by norm_num)
  have hz : Tame 1 (fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ) + Complex.I * ((q.2 - π : ℝ) : ℂ)) :=
    Tame.fst.ofReal.add (((Tame.snd.sub (Tame.const π)).ofReal.const_mul Complex.I).mono zero_le_one)
  have h2 : Tame 1 (fun q : ℝ × ℝ => ∑ j ∈ Finset.Ico (2 : ℕ) 7,
      exp (-q.1 / 2) ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
        potential l j m * (Complex.exp (-Complex.I * (j : ℂ) * ((q.2 : ℝ) : ℂ) / 2) * phase j *
          (((q.1 : ℝ) : ℂ) + Complex.I * ((q.2 - π : ℝ) : ℂ)) ^ m).re) := by
    refine Tame.sum _ fun j _ => ?_
    have hrot : Tame 0 (fun q : ℝ × ℝ => Complex.exp (-Complex.I * (j : ℂ) * ((q.2 : ℝ) : ℂ) / 2)) :=
      (Tame.cexp_snd (-Complex.I * (j : ℂ) / 2) (by simp)).congr fun q _ => by ring_nf
    have hin : Tame ((j : ℝ) / 2) (fun q : ℝ × ℝ => ∑ m ∈ Finset.range (j / 2 + 1),
        potential l j m * (Complex.exp (-Complex.I * (j : ℂ) * ((q.2 : ℝ) : ℂ) / 2) * phase j *
          (((q.1 : ℝ) : ℂ) + Complex.I * ((q.2 - π : ℝ) : ℂ)) ^ m).re) := by
      refine Tame.sum _ fun m hm => ?_
      have hm' : (m : ℝ) ≤ j / 2 := by
        rw [Finset.mem_range] at hm
        have : 2 * m ≤ j := by omega
        have : ((2 * m : ℕ) : ℝ) ≤ j := by exact_mod_cast this
        push_cast at this; linarith
      exact ((((hrot.mul (Tame.const (phase j))).mul (hz.pow m)).re.const_mul _)).mono
        (by linarith)
    exact ((tame_t.pow j).mul hin).mono (by linarith)
  exact ((h0.add h1).add h2).congr fun q _ => rfl

lemma exterior_tame (l : ℝ) : Tame 1 (fun q : ℝ × ℝ => exterior l q.1 q.2) :=
  (((harmonic_tame l).add (elementary_tame l)).add (packet_tame l)).congr fun q _ => rfl

/-- The matched perturbation stream: ‖Dp(ξ, θ)‖ ≤ C e^ξ on the strip off finitely many lines. -/
theorem matched_tame (l : ℝ) : Tame 1 (fun q : ℝ × ℝ => matched l q.1 q.2) := by
  have hχ : Tame 0 (fun q : ℝ × ℝ => rise (bx 167) (bx 174) q.1) := Tame.pw_fst (pw_rise _ _)
  have := (Tame.of_eq (zero_add 1) (((Tame.const (1 : ℝ)).sub hχ).mul (interior_tame l))).add
    (Tame.of_eq (zero_add 1) (hχ.mul (exterior_tame l)))
  exact this.congr fun q _ => rfl

end Karman.Wake.Base

#print axioms Karman.Wake.Base.matched_tame
