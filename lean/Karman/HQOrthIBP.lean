import Karman.CurlIdentity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Analysis behind the H/Q orthogonality (`HQOrth`)

Three facts of ordinary analysis, used in `Karman.HQOrth`:

* **Integration by parts on the plane** (`ibp_zero`): for `f g : ℝ² → ℂ` Lipschitz, `f` with compact support,
  `∫ conj(∂ᵢf) g + conj(f) ∂ᵢg = 0` (∂ᵢ the a.e. derivative `partialD`). Proof by difference quotients, as in
  `CurlIdentity`: translation invariance gives `∫ conj(dq f h) g = −∫ conj f · dq g (−h)` exactly, and both
  sides converge by dominated convergence.
* **`P ∘ log` is Lipschitz on `{1 ≤ |z|}`** for `P` Lipschitz and `2πi`-periodic (`lipOn_log`), from
  `‖log (w/z)‖ ≤ (1 + 2π)‖w − z‖` there (`norm_log_div_le`).
* **The odd extension** `oddExt Q w = ±Q w` (sign of `sin (Im w)`) of a Lipschitz `Q` vanishing where
  `sin (Im w) = 0` is Lipschitz with the same constant (`lip_oddExt`, by pasting along a segment).
-/

noncomputable section
namespace Karman.Wake
namespace HQ
open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate NNReal Real

/-! ## 1. Integration by parts -/

lemma integrable_of_cpt {u : Point → ℂ} {K : Set Point} (hK : IsCompact K)
    (hm : AEStronglyMeasurable u volume) (C : ℝ) (hb : ∀ x ∈ K, ‖u x‖ ≤ C)
    (hz : ∀ x, x ∉ K → u x = 0) : Integrable u := by
  have e : u = K.indicator u := by
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hz x hx]
  rw [e, integrable_indicator_iff hK.measurableSet]
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hm
    ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hb))

lemma norm_axis_le (i : Idx) : ‖axis i‖ ≤ 1 := by
  fin_cases i <;> simp [axis]

lemma norm_partialD_le {g : Point → ℂ} {K : ℝ≥0} (hg : LipschitzWith K g) (i : Idx) (x : Point) :
    ‖partialD i g x‖ ≤ K := by
  unfold partialD
  calc ‖fderiv ℝ g x (axis i)‖ ≤ ‖fderiv ℝ g x‖ * ‖axis i‖ := (fderiv ℝ g x).le_opNorm _
    _ ≤ K * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hg) (norm_axis_le i) (norm_nonneg _)
        K.2
    _ = K := mul_one _

lemma partialD_eq_zero_of {f : Point → ℂ} {x : Point} (hx : x ∉ tsupport f) (i : Idx) :
    partialD i f x = 0 := by
  have : fderiv ℝ f x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ (Function.mem_support.mpr h))
  simp [partialD, this]

lemma measurable_partialD (g : Point → ℂ) (i : Idx) : Measurable (partialD i g) :=
  measurable_fderiv_apply_const ℝ g (axis i)

section IBP
variable {f g : Point → ℂ} {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hfc : HasCompactSupport f)
  (hg : LipschitzWith Kg g)
include hf hfc hg

lemma integrable_dfg (i : Idx) : Integrable (fun x => conj (partialD i f x) * g x) := by
  obtain ⟨M, hM⟩ := hfc.isCompact.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine integrable_of_cpt hfc.isCompact
    ((Complex.continuous_conj.measurable.comp (measurable_partialD f i)).mul
      hg.continuous.measurable).aestronglyMeasurable (Kf * M) (fun x hx => ?_) (fun x hx => ?_)
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_partialD_le hf i x) (hM x hx) (norm_nonneg _) Kf.2
  · rw [partialD_eq_zero_of hx]; simp

lemma integrable_fdg (i : Idx) : Integrable (fun x => conj (f x) * partialD i g x) := by
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
  refine integrable_of_cpt hfc.isCompact
    ((Complex.continuous_conj.comp hf.continuous).measurable.mul
      (measurable_partialD g i)).aestronglyMeasurable (M * Kg) (fun x _ => ?_) (fun x hx => ?_)
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hM x) (norm_partialD_le hg i x) (norm_nonneg _)
      ((norm_nonneg _).trans (hM x))
  · rw [image_eq_zero_of_notMem_tsupport hx]; simp

omit hf hg in
/-- The exact translation identity for difference quotients. -/
lemma dq_ibp (hfc' : Continuous f) (hgc : Continuous g) (v : Point) (h : ℝ) :
    ∫ x, conj (VK.dq f v h x) * g x = -∫ x, conj (f x) * VK.dq g v (-h) x := by
  have ia : Integrable (fun x => conj (f (x + h • v)) * g x) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.mul_right ?_
    exact (hfc.comp_homeomorph (Homeomorph.addRight (h • v))).comp_left (g := conj) (map_zero _)
  have ib : Integrable (fun x => conj (f x) * g (x + (-h) • v)) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact HasCompactSupport.mul_right (hfc.comp_left (g := conj) (map_zero _))
  have ic : Integrable (fun x => conj (f x) * g x) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact HasCompactSupport.mul_right (hfc.comp_left (g := conj) (map_zero _))
  have tr : ∫ x, conj (f (x + h • v)) * g x = ∫ x, conj (f x) * g (x + (-h) • v) := by
    rw [← integral_add_right_eq_self (fun x => conj (f x) * g (x + (-h) • v)) (h • v)]
    congr 1
    funext x
    congr 2
    rw [neg_smul, add_neg_cancel_right]
  have e1 : ∀ x, conj (VK.dq f v h x) * g x =
      (h : ℂ)⁻¹ * (conj (f (x + h • v)) * g x - conj (f x) * g x) := by
    intro x; simp only [VK.dq, map_mul, map_inv₀, map_sub, Complex.conj_ofReal]; ring
  have e2 : ∀ x, conj (f x) * VK.dq g v (-h) x =
      -((h : ℂ)⁻¹ * (conj (f x) * g (x + (-h) • v) - conj (f x) * g x)) := by
    intro x; simp only [VK.dq, Complex.ofReal_neg, inv_neg]; ring
  simp_rw [e1, e2]
  rw [integral_neg, neg_neg, integral_const_mul, integral_const_mul, integral_sub ia ic,
    integral_sub ib ic, tr]

/-- **Integration by parts on the plane**: `∫ conj(∂ᵢf) g = −∫ conj(f) ∂ᵢg`. -/
theorem ibp (i : Idx) :
    ∫ x, conj (partialD i f x) * g x = -∫ x, conj (f x) * partialD i g x := by
  set v := axis i
  have hv : ‖v‖ ≤ 1 := norm_axis_le i
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs0 : ∀ n, s n ≠ 0 := fun n => by positivity
  have hs1 : ∀ n, |s n| ≤ 1 := fun n => by
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  have hns : Tendsto (fun n => -s n) atTop (𝓝 0) := by simpa using hs.neg
  have hns0 : ∀ n, -s n ≠ 0 := fun n => neg_ne_zero.2 (hs0 n)
  set K := cthickening 1 (tsupport f)
  have hK : IsCompact K := hfc.isCompact.cthickening
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  -- left side
  have L : Tendsto (fun n => ∫ x, conj (VK.dq f v (s n) x) * g x) atTop
      (𝓝 (∫ x, conj (partialD i f x) * g x)) := by
    have hb : Integrable (K.indicator fun _ => (Kf * Mg : ℝ)) :=
      (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hb (fun n => ?_) ?_
    · exact ((Complex.continuous_conj.comp (VK.continuous_dq hf.continuous v _)).mul
        hg.continuous).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_mul, Complex.norm_conj]
        exact mul_le_mul (VK.norm_dq_le hf hv _ x) (hMg x hx) (norm_nonneg _) Kf.2
      · rw [indicator_of_notMem hx, VK.dq_eq_zero_of hv (hs1 n) hx]
        simp
    · filter_upwards [hf.ae_differentiableAt] with x hfx
      exact ((Complex.continuous_conj.tendsto _).comp (VK.tendsto_dq hfx v hs hs0)).mul
        tendsto_const_nhds
  -- right side
  have R : Tendsto (fun n => ∫ x, conj (f x) * VK.dq g v (-s n) x) atTop
      (𝓝 (∫ x, conj (f x) * partialD i g x)) := by
    set T := tsupport f
    have hT : IsCompact T := hfc.isCompact
    have hb : Integrable (T.indicator fun _ => (Mf * Kg : ℝ)) :=
      (integrableOn_const hT.measure_lt_top.ne).integrable_indicator hT.measurableSet
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hb (fun n => ?_) ?_
    · exact ((Complex.continuous_conj.comp hf.continuous).mul
        (VK.continuous_dq hg.continuous v _)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ T
      · rw [indicator_of_mem hx, norm_mul, Complex.norm_conj]
        exact mul_le_mul (hMf x) (VK.norm_dq_le hg hv _ x) (norm_nonneg _)
          ((norm_nonneg _).trans (hMf x))
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
        simp
    · filter_upwards [hg.ae_differentiableAt] with x hgx
      exact tendsto_const_nhds.mul (VK.tendsto_dq hgx v hns hns0)
  have E : (fun n => ∫ x, conj (VK.dq f v (s n) x) * g x) =
      fun n => -∫ x, conj (f x) * VK.dq g v (-s n) x := by
    funext n
    exact dq_ibp hfc hf.continuous hg.continuous v (s n)
  rw [E] at L
  exact tendsto_nhds_unique L R.neg

/-- `∫ (conj(∂ᵢf) g + conj(f) ∂ᵢg) = 0`. -/
theorem ibp_zero (i : Idx) :
    ∫ x, (conj (partialD i f x) * g x + conj (f x) * partialD i g x) = 0 := by
  rw [integral_add (integrable_dfg hf hfc hg i) (integrable_fdg hf hfc hg i), ibp hf hfc hg i]
  ring

lemma integrable_ibp (i : Idx) :
    Integrable (fun x => conj (partialD i f x) * g x + conj (f x) * partialD i g x) :=
  (integrable_dfg hf hfc hg i).add (integrable_fdg hf hfc hg i)

end IBP

/-! ## 2. `P ∘ log` is Lipschitz away from the disc -/

lemma log_sub_log_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : |Real.log a - Real.log b| ≤ |a - b| := by
  have half : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → Real.log a - Real.log b ≤ |a - b| := by
    intro a b ha hb
    have hb0 : 0 < b := by linarith
    have h1 : Real.log a - Real.log b = Real.log (a / b) := (Real.log_div (by linarith) hb0.ne').symm
    have h2 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h3 : a / b - 1 = (a - b) / b := by field_simp
    have h4 : (a - b) / b ≤ |a - b| := by
      rw [div_le_iff₀ hb0]
      have := le_abs_self (a - b)
      nlinarith [abs_nonneg (a - b)]
    linarith
  rw [abs_le]
  constructor
  · have := half b a hb ha
    rw [abs_sub_comm] at this
    linarith
  · exact half a b ha hb

/-- `‖log (w / z)‖ ≤ (1 + 2π) ‖w − z‖` for `|z|, |w| ≥ 1`. -/
lemma norm_log_div_le {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    ‖Complex.log (w / z)‖ ≤ (1 + 2 * π) * ‖w - z‖ := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  set u := w / z with hu
  have hwz : ‖w - z‖ = ‖z‖ * ‖u - 1‖ := by
    rw [← norm_mul, hu, mul_sub, mul_div_cancel₀ _ hz0, mul_one]
  have hpi : 0 < π := Real.pi_pos
  by_cases hsmall : ‖u - 1‖ ≤ 1 / 2
  · have h := Complex.norm_log_one_add_half_le_self hsmall
    rw [add_sub_cancel] at h
    calc ‖Complex.log u‖ ≤ 3 / 2 * ‖u - 1‖ := h
      _ ≤ 3 / 2 * (‖z‖ * ‖u - 1‖) := by
          gcongr; nlinarith [norm_nonneg (u - 1)]
      _ ≤ (1 + 2 * π) * ‖w - z‖ := by
          rw [hwz]; gcongr; linarith [Real.pi_gt_three]
  · push Not at hsmall
    have hre : |(Complex.log u).re| ≤ ‖w - z‖ := by
      rw [Complex.log_re, hu, norm_div, Real.log_div (by linarith) (by linarith)]
      refine (log_sub_log_le hw hz).trans ?_
      exact abs_norm_sub_norm_le w z
    have him : |(Complex.log u).im| ≤ π := by
      rw [Complex.log_im]; exact Complex.abs_arg_le_pi u
    have hbig : 1 / 2 ≤ ‖w - z‖ := by
      rw [hwz]; nlinarith [norm_nonneg (u - 1)]
    calc ‖Complex.log u‖ ≤ |(Complex.log u).re| + |(Complex.log u).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ ‖w - z‖ + π := add_le_add hre him
      _ ≤ (1 + 2 * π) * ‖w - z‖ := by nlinarith

/-- The constant `1 + 2π`. -/
def cLog : ℝ≥0 := ⟨1 + 2 * π, by positivity⟩

/-- A `2πi`-periodic function takes the same value at `log (exp w)` and `w`. -/
lemma per_log_exp {P : ℂ → ℂ} (hper : ∀ w, P (w + 2 * π * Complex.I) = P w) (w : ℂ) :
    P (Complex.log (Complex.exp w)) = P w := by
  have hp : Function.Periodic P (2 * π * Complex.I) := hper
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (Complex.exp_log (Complex.exp_ne_zero w))
  rw [hn]
  exact (hp.int_mul n) w

/-- **`P ∘ log` is Lipschitz on `{1 ≤ |z|}`** for `P` Lipschitz and `2πi`-periodic. -/
theorem lipOn_log {P : ℂ → ℂ} {K : ℝ≥0} (hP : LipschitzWith K P)
    (hper : ∀ w, P (w + 2 * π * Complex.I) = P w) :
    LipschitzOnWith (K * cLog) (fun z => P (Complex.log z)) {z | 1 ≤ ‖z‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  have hp : Function.Periodic P (2 * π * Complex.I) := hper
  have hw0 : w ≠ 0 := by
    intro h; simp only [mem_setOf_eq] at hw; rw [h, norm_zero] at hw; linarith
  have hex : Complex.exp (Complex.log w + Complex.log (z / w)) = Complex.exp (Complex.log z) := by
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log (div_ne_zero (by
      intro h; simp only [mem_setOf_eq] at hz; rw [h, norm_zero] at hz; linarith) hw0),
      Complex.exp_log (by intro h; simp only [mem_setOf_eq] at hz; rw [h, norm_zero] at hz; linarith),
      mul_div_cancel₀ _ hw0]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hex.symm
  have hz' : P (Complex.log z) = P (Complex.log w + Complex.log (z / w)) := by
    rw [hn]; exact (hp.int_mul n) _
  rw [hz', dist_eq_norm, dist_eq_norm]
  calc ‖P (Complex.log w + Complex.log (z / w)) - P (Complex.log w)‖
      ≤ K * ‖Complex.log w + Complex.log (z / w) - Complex.log w‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]; exact hP.dist_le_mul _ _
    _ = K * ‖Complex.log (z / w)‖ := by rw [add_sub_cancel_left]
    _ ≤ K * ((1 + 2 * π) * ‖z - w‖) := by
        gcongr; exact norm_log_div_le hw hz
    _ = ↑(K * cLog) * ‖z - w‖ := by
        have hc : ((K * cLog : ℝ≥0) : ℝ) = K * (1 + 2 * π) := rfl
        rw [hc]; ring

/-! ## 3. The odd extension -/

/-- Pasting two `K`-Lipschitz functions along closed sets covering `ℂ`. -/
lemma lip_paste {f g₁ g₂ : ℂ → ℂ} {K : ℝ≥0} {S₁ S₂ : Set ℂ} (h1 : IsClosed S₁) (h2 : IsClosed S₂)
    (hcov : ∀ x, x ∈ S₁ ∨ x ∈ S₂) (hg₁ : LipschitzWith K g₁) (hg₂ : LipschitzWith K g₂)
    (e₁ : ∀ x ∈ S₁, f x = g₁ x) (e₂ : ∀ x ∈ S₂, f x = g₂ x) : LipschitzWith K f := by
  have cross : ∀ x y, x ∈ S₁ → y ∈ S₂ → dist (f x) (f y) ≤ K * dist x y := by
    intro x y hx hy
    obtain ⟨p, hps, hp1, hp2⟩ := isPreconnected_closed_iff.1 (convex_segment x y).isPreconnected
      S₁ S₂ h1 h2 (fun p _ => hcov p) ⟨x, left_mem_segment ℝ x y, hx⟩
      ⟨y, right_mem_segment ℝ x y, hy⟩
    calc dist (f x) (f y) ≤ dist (f x) (f p) + dist (f p) (f y) := dist_triangle _ _ _
      _ = dist (g₁ x) (g₁ p) + dist (g₂ p) (g₂ y) := by
          congr 1
          · rw [e₁ x hx, e₁ p hp1]
          · rw [e₂ p hp2, e₂ y hy]
      _ ≤ K * dist x p + K * dist p y := add_le_add (hg₁.dist_le_mul _ _) (hg₂.dist_le_mul _ _)
      _ = K * dist x y := by rw [← mul_add, dist_add_dist_of_mem_segment hps]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rcases hcov x with hx | hx <;> rcases hcov y with hy | hy
  · rw [e₁ x hx, e₁ y hy]; exact hg₁.dist_le_mul _ _
  · exact cross x y hx hy
  · rw [dist_comm, dist_comm x]; exact cross y x hy hx
  · rw [e₂ x hx, e₂ y hy]; exact hg₂.dist_le_mul _ _

/-- The odd extension: `Q w` where `sin (Im w) ≥ 0`, `−Q w` where `sin (Im w) < 0`. -/
def oddExt (Q : ℂ → ℂ) (w : ℂ) : ℂ := if 0 ≤ Real.sin w.im then Q w else -Q w

theorem lip_oddExt {Q : ℂ → ℂ} {K : ℝ≥0} (hQ : LipschitzWith K Q)
    (h0 : ∀ w : ℂ, Real.sin w.im = 0 → Q w = 0) : LipschitzWith K (oddExt Q) := by
  have hc : Continuous (fun w : ℂ => Real.sin w.im) := by fun_prop
  have hneg : LipschitzWith K (fun w => -Q w) :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [dist_neg_neg]; exact hQ.dist_le_mul x y
  refine lip_paste (S₁ := {w | 0 ≤ Real.sin w.im}) (S₂ := {w | Real.sin w.im ≤ 0})
    (isClosed_le continuous_const hc) (isClosed_le hc continuous_const)
    (fun x => le_total 0 (Real.sin x.im)) hQ hneg (fun x hx => ?_) (fun x hx => ?_)
  · simp only [oddExt, if_pos (show 0 ≤ Real.sin x.im from hx)]
  · simp only [mem_setOf_eq] at hx
    by_cases h : 0 ≤ Real.sin x.im
    · simp only [oddExt, if_pos h, h0 x (le_antisymm hx h), neg_zero]
    · simp only [oddExt, if_neg h]

theorem oddExt_periodic (Q : ℂ → ℂ) (hper : ∀ w, Q (w + 2 * π * Complex.I) = Q w) (w : ℂ) :
    oddExt Q (w + 2 * π * Complex.I) = oddExt Q w := by
  have him : (w + 2 * π * Complex.I).im = w.im + 2 * π := by simp
  simp only [oddExt, him, Real.sin_add_two_pi, hper]

theorem oddExt_conj (Q : ℂ → ℂ) (heven : ∀ w, Q (conj w) = Q w)
    (h0 : ∀ w : ℂ, Real.sin w.im = 0 → Q w = 0) (w : ℂ) :
    oddExt Q (conj w) = -oddExt Q w := by
  have him : (conj w).im = -w.im := Complex.conj_im w
  rcases lt_trichotomy (Real.sin w.im) 0 with h | h | h
  · have h' : 0 ≤ Real.sin (conj w).im := by rw [him, Real.sin_neg]; linarith
    simp only [oddExt, if_pos h', if_neg (not_le.2 h), heven, neg_neg]
  · have h' : Real.sin (conj w).im = 0 := by rw [him, Real.sin_neg, h, neg_zero]
    simp only [oddExt, h0 _ h', h0 _ h, ite_self, neg_zero]
  · have h' : ¬ 0 ≤ Real.sin (conj w).im := by rw [him, Real.sin_neg]; linarith
    simp only [oddExt, if_neg h', if_pos h.le, heven]

end HQ
end Karman.Wake

#print axioms Karman.Wake.HQ.ibp
#print axioms Karman.Wake.HQ.ibp_zero
#print axioms Karman.Wake.HQ.lipOn_log
#print axioms Karman.Wake.HQ.lip_oddExt
