import Karman.ProjPoincare
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The projection Poincaré inequality for degrees 0 and 1

* `periodic_wirtinger`: for `g` Lipschitz on `[x₀, x₀ + L]` with `g x₀ = g (x₀ + L)`,
  `∫ |g − ḡ|² ≤ (L/(2π))² ∫ |g'|²` (Fourier series on the circle: Parseval
  `hasSum_sq_fourierCoeffOn`, and `ĝ'(n) = (2πin/L) ĝ(n)` from integration by parts for absolutely
  continuous functions, the boundary term cancelling by periodicity).
* `projPoincare_zero : ProjPoincare 0 (π ^ 2)`: the even reflection about `x₀ + a`.
* `projPoincare_one : ProjPoincare 1 (4 * π ^ 2)`: `u` minus its chord, which vanishes at both ends.
* `not_projPoincare_zero`: the constant π² cannot be raised (u = cos on [0, π]).
-/

noncomputable section
namespace Karman.Wake.Poinc
open MeasureTheory Set Filter Complex intervalIntegral
open scoped ComplexConjugate Topology NNReal Interval Real

/-! ## Interval bookkeeping -/

lemma ae_ne_pt (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]

lemma integral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    {f g : ℝ → E} (hab : a ≤ b) (h : ∀ x ∈ Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_ne_pt b] with x hb hx
  rw [uIoc_of_le hab] at hx
  exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hb⟩

lemma ii_of_bound {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f : ℝ → E} (hab : a ≤ b)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc a b))) (C : ℝ)
    (hC : ∀ x ∈ Ioo a b, ‖f x‖ ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.of_bound hf C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_ne_pt b] with x hb hx
  exact hC x ⟨hx.1, lt_of_le_of_ne hx.2 hb⟩

lemma memLp_of_bound {a b : ℝ} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc a b))) (C : ℝ)
    (hC : ∀ x ∈ Ioo a b, ‖f x‖ ≤ C) : MemLp f 2 (volume.restrict (Ioc a b)) := by
  refine MemLp.of_bound hf C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_ne_pt b] with x hb hx
  exact hC x ⟨hx.1, lt_of_le_of_ne hx.2 hb⟩

/-! ## Lipschitz functions on an interval -/

section Lip
variable {a b : ℝ} {K : ℝ≥0} {F : ℝ → ℂ}

lemma lip_deriv_bound (hF : LipschitzOnWith K F (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    ‖deriv F x‖ ≤ K :=
  norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hF

lemma lip_ac (hab : a ≤ b) (hF : LipschitzOnWith K F (Icc a b)) :
    AbsolutelyContinuousOnInterval F a b := by
  have h : LipschitzOnWith K F (uIcc a b) := by rwa [uIcc_of_le hab]
  exact h.absolutelyContinuousOnInterval

lemma deriv_aesm (F : ℝ → ℂ) : AEStronglyMeasurable (deriv F) (volume.restrict (Ioc a b)) :=
  (measurable_deriv F).aestronglyMeasurable

lemma lip_deriv_memLp (hF : LipschitzOnWith K F (Icc a b)) :
    MemLp (deriv F) 2 (volume.restrict (Ioc a b)) :=
  memLp_of_bound (deriv_aesm F) K fun _ hx => lip_deriv_bound hF hx

lemma lip_deriv_sq_ii (hab : a ≤ b) (hF : LipschitzOnWith K F (Icc a b)) :
    IntervalIntegrable (fun x => ‖deriv F x‖ ^ 2) volume a b :=
  ii_of_bound hab (((measurable_deriv F).norm.pow_const 2).aestronglyMeasurable) ((K : ℝ) ^ 2)
    fun x hx => by
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (lip_deriv_bound hF hx) 2

end Lip

/-! ## The fundamental theorem of calculus for complex absolutely continuous functions -/

section FTC
variable {a b : ℝ} {F : ℝ → ℂ}

lemma ac_clm (L : ℂ →L[ℝ] ℝ) (hF : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (fun x => L (F x)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hF (ε / (‖L‖ + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hl => ?_⟩
  have hL : 0 < ‖L‖ + 1 := by positivity
  calc ∑ i ∈ Finset.range E.1, dist (L (F (E.2 i).1)) (L (F (E.2 i).2))
      ≤ ∑ i ∈ Finset.range E.1, (‖L‖ + 1) * dist (F (E.2 i).1) (F (E.2 i).2) := by
        gcongr with i
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact (L.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ = (‖L‖ + 1) * ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) :=
        (Finset.mul_sum _ _ _).symm
    _ < (‖L‖ + 1) * (ε / (‖L‖ + 1)) := mul_lt_mul_of_pos_left (h E hE hl) hL
    _ = ε := by field_simp

lemma deriv_clm (L : ℂ →L[ℝ] ℝ) {x : ℝ} (hd : DifferentiableAt ℝ F x) :
    deriv (fun y => L (F y)) x = L (deriv F x) :=
  (L.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

lemma ac_ae_diff (hF : AbsolutelyContinuousOnInterval F a b) :
    ∀ᵐ x, x ∈ uIcc a b → DifferentiableAt ℝ F x :=
  hF.boundedVariationOn.ae_differentiableAt_of_mem_uIcc

lemma ac_deriv_ii (hF : AbsolutelyContinuousOnInterval F a b) :
    IntervalIntegrable (deriv F) volume a b := by
  have h1 := (ac_clm reCLM hF).intervalIntegrable_deriv
  have h2 := (ac_clm imCLM hF).intervalIntegrable_deriv
  have h3 : IntervalIntegrable (fun x => ((deriv (fun y => reCLM (F y)) x : ℝ) : ℂ) +
      ((deriv (fun y => imCLM (F y)) x : ℝ) : ℂ) * I) volume a b :=
    (show IntervalIntegrable (fun x => ((deriv (fun y => reCLM (F y)) x : ℝ) : ℂ)) volume a b
      from ⟨h1.1.ofReal, h1.2.ofReal⟩).add
    ((show IntervalIntegrable (fun x => ((deriv (fun y => imCLM (F y)) x : ℝ) : ℂ)) volume a b
      from ⟨h2.1.ofReal, h2.2.ofReal⟩).mul_const I)
  refine h3.congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ac_ae_diff hF] with x hx hxI
  have hd := hx (uIoc_subset_uIcc hxI)
  rw [deriv_clm reCLM hd, deriv_clm imCLM hd, reCLM_apply, imCLM_apply]
  exact re_add_im _

/-- FTC for a complex function absolutely continuous on `[a, b]`. -/
lemma ac_ftc (hF : AbsolutelyContinuousOnInterval F a b) :
    ∫ x in a..b, deriv F x = F b - F a := by
  have hI := ac_deriv_ii hF
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (∫ x in a..b, deriv F x) = L (F b) - L (F a) := by
    intro L
    calc L (∫ x in a..b, deriv F x) = ∫ x in a..b, L (deriv F x) :=
          (L.intervalIntegral_comp_comm hI).symm
      _ = ∫ x in a..b, deriv (fun y => L (F y)) x := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [ac_ae_diff hF] with x hx hxI
          exact (deriv_clm L (hx (uIoc_subset_uIcc hxI))).symm
      _ = L (F b) - L (F a) := (ac_clm L hF).integral_deriv_eq_sub
  apply Complex.ext
  · simpa using key reCLM
  · simpa using key imCLM

end FTC

/-! ## Fourier coefficients of the derivative -/

/-- For `h` absolutely continuous on `[a, b]` with `h a = h b`, the `n`-th Fourier coefficient of `h'`
is `2πin/(b − a)` times that of `h` (n ≠ 0). -/
lemma coeff_deriv {a b : ℝ} (hab : a < b) {h : ℝ → ℂ} (hh : AbsolutelyContinuousOnInterval h a b)
    (hper : h a = h b) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn hab (deriv h) n = 2 * π * I * n / (b - a) * fourierCoeffOn hab h n := by
  have hT : Fact (0 < b - a) := ⟨by linarith⟩
  set c : ℂ := ((b - a : ℝ) : ℂ) / (-2 * π * I * n) with hc
  have hEd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => c * fourier (-n) (y : AddCircle (b - a)))
      (fourier (-n) (x : AddCircle (b - a))) x := fun x => has_antideriv_at_fourier_neg hT hn x
  have he : Continuous fun x : ℝ => (fourier (-n) (x : AddCircle (b - a)) : ℂ) :=
    (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)
  have hE1 : ContDiff ℝ 1 (fun y : ℝ => c * fourier (-n) (y : AddCircle (b - a))) := by
    refine contDiff_one_iff_deriv.2 ⟨fun x => (hEd x).differentiableAt, ?_⟩
    rw [show deriv (fun y : ℝ => c * fourier (-n) (y : AddCircle (b - a))) =
      fun x : ℝ => (fourier (-n) (x : AddCircle (b - a)) : ℂ) from funext fun x => (hEd x).deriv]
    exact he
  have hEac : AbsolutelyContinuousOnInterval
      (fun y : ℝ => c * fourier (-n) (y : AddCircle (b - a))) a b :=
    hE1.contDiffOn.absolutelyContinuousOnInterval
  have hPac : AbsolutelyContinuousOnInterval
      (fun y : ℝ => c * fourier (-n) (y : AddCircle (b - a)) * h y) a b := by
    simpa only [smul_eq_mul] using hEac.fun_smul hh
  have hs2 : (b : AddCircle (b - a)) = (a : AddCircle (b - a)) := by
    simpa using AddCircle.coe_add_period (b - a) a
  have h0 : ∫ x in a..b, deriv (fun y : ℝ => c * fourier (-n) (y : AddCircle (b - a)) * h y) x
      = 0 := by
    rw [ac_ftc hPac, hs2, hper, sub_self]
  have hprod : ∫ x in a..b, deriv (fun y : ℝ => c * fourier (-n) (y : AddCircle (b - a)) * h y) x =
      ∫ x in a..b, ((fourier (-n) (x : AddCircle (b - a)) : ℂ) * h x +
        c * ((fourier (-n) (x : AddCircle (b - a)) : ℂ) * deriv h x)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ac_ae_diff hh] with x hx hxI
    refine ((hEd x).mul (hx (uIoc_subset_uIcc hxI)).hasDerivAt).deriv.trans ?_
    ring
  have hi1 : IntervalIntegrable
      (fun x : ℝ => (fourier (-n) (x : AddCircle (b - a)) : ℂ) * h x) volume a b :=
    (he.continuousOn.mul hh.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun x : ℝ => (fourier (-n) (x : AddCircle (b - a)) : ℂ) * deriv h x) volume a b :=
    (ac_deriv_ii hh).continuousOn_mul he.continuousOn
  rw [hprod, intervalIntegral.integral_add hi1 (hi2.const_mul c),
    intervalIntegral.integral_const_mul] at h0
  have key : ∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • h x =
      -(c * ∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • deriv h x) := by
    simp only [smul_eq_mul]
    linear_combination h0
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, key, hc]
  have hba : ((b : ℂ) - a) ≠ 0 := by
    rw [← ofReal_sub]; exact ofReal_ne_zero.2 hT.out.ne'
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [real_smul]
  push_cast
  field_simp

lemma coeff_deriv_norm {a b : ℝ} (hab : a < b) {h : ℝ → ℂ}
    (hh : AbsolutelyContinuousOnInterval h a b) (hper : h a = h b) {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeffOn hab (deriv h) n‖ = 2 * π * |(n : ℝ)| / (b - a) * ‖fourierCoeffOn hab h n‖ := by
  rw [coeff_deriv hab hh hper hn, norm_mul]
  congr 1
  have e : (2 * π * I * n / (b - a) : ℂ) = ((2 * π * n / (b - a) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
    abs_of_pos (sub_pos.2 hab), abs_of_pos Real.pi_pos, abs_two]

/-! ## Wirtinger's inequality for periodic Lipschitz functions -/

lemma wirt_term {a b : ℝ} (hab : a < b) {h : ℝ → ℂ} (hh : AbsolutelyContinuousOnInterval h a b)
    (hper : h a = h b) (h0 : fourierCoeffOn hab h 0 = 0) (n : ℤ) :
    ‖fourierCoeffOn hab h n‖ ^ 2 ≤
      ((b - a) / (2 * π)) ^ 2 * ‖fourierCoeffOn hab (deriv h) n‖ ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [h0, norm_zero, zero_pow two_ne_zero]; positivity
  rw [coeff_deriv_norm hab hh hper hn]
  have hba : 0 < b - a := sub_pos.2 hab
  have hba' : b - a ≠ 0 := hba.ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have e : ((b - a) / (2 * π)) ^ 2 * (2 * π * |(n : ℝ)| / (b - a) * ‖fourierCoeffOn hab h n‖) ^ 2
      = |(n : ℝ)| ^ 2 * ‖fourierCoeffOn hab h n‖ ^ 2 := by
    field_simp
  rw [e]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1)

lemma wirt_core {a b : ℝ} (hab : a < b) {h : ℝ → ℂ} {K : ℝ≥0}
    (hh : LipschitzOnWith K h (Icc a b)) (hper : h a = h b) (h0 : fourierCoeffOn hab h 0 = 0) :
    ∫ x in a..b, ‖h x‖ ^ 2 ≤ ((b - a) / (2 * π)) ^ 2 * ∫ x in a..b, ‖deriv h x‖ ^ 2 := by
  have hac := lip_ac hab.le hh
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.continuousOn
  have hL2 : MemLp h 2 (volume.restrict (Ioc a b)) :=
    memLp_of_bound ((hh.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) C
      fun x hx => hC x (Ioo_subset_Icc_self hx)
  have S1 := hasSum_sq_fourierCoeffOn hab hL2
  have S2 := (hasSum_sq_fourierCoeffOn hab (lip_deriv_memLp hh)).mul_left
    (((b - a) / (2 * π)) ^ 2)
  have hle := hasSum_le (wirt_term hab hac hper h0) S1 S2
  rw [smul_eq_mul, smul_eq_mul, mul_left_comm] at hle
  exact le_of_mul_le_mul_left hle (inv_pos.2 (sub_pos.2 hab))

/-- **Wirtinger's inequality.** For `g` Lipschitz on `[x₀, x₀ + L]` with `g x₀ = g (x₀ + L)`,
`∫ |g − ḡ|² ≤ (L/(2π))² ∫ |g'|²`, `ḡ` the mean of `g`. -/
theorem periodic_wirtinger {x₀ L : ℝ} {g : ℝ → ℂ} (hL : 0 < L)
    (hg : ∃ K, LipschitzOnWith K g (Icc x₀ (x₀ + L))) (hper : g x₀ = g (x₀ + L)) :
    ∫ x in x₀..x₀ + L, ‖g x - (L : ℂ)⁻¹ * ∫ y in x₀..x₀ + L, g y‖ ^ 2 ≤
      (L / (2 * π)) ^ 2 * ∫ x in x₀..x₀ + L, ‖deriv g x‖ ^ 2 := by
  obtain ⟨K, hK⟩ := hg
  set c : ℂ := (L : ℂ)⁻¹ * ∫ y in x₀..x₀ + L, g y with hc
  have hab : x₀ < x₀ + L := by linarith
  have hh : LipschitzOnWith K (fun x => g x - c) (Icc x₀ (x₀ + L)) := fun x hx y hy => by
    simp only [edist_sub_right]; exact hK hx hy
  have hint : ∫ x in x₀..x₀ + L, (g x - c) = 0 := by
    have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
    rw [intervalIntegral.integral_sub (hK.continuousOn.intervalIntegrable_of_Icc hab.le)
      intervalIntegrable_const, intervalIntegral.integral_const, add_sub_cancel_left, real_smul,
      hc, ← mul_assoc, mul_inv_cancel₀ hL', one_mul, sub_self]
  have h0 : fourierCoeffOn hab (fun x => g x - c) 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul]
    rw [hint, smul_zero]
  have key := wirt_core hab hh (by simp only [hper]) h0
  simpa only [add_sub_cancel_left, deriv_sub_const] using key

/-! ## Best approximation by the projection -/

lemma norm_add_sq_eq (f w : ℂ) : ‖f + w‖ ^ 2 = ‖f‖ ^ 2 + ‖w‖ ^ 2 + 2 * (conj w * f).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, normSq_add, mul_comm (conj w) f]

lemma pyth {a b : ℝ} (hab : a ≤ b) {f w : ℝ → ℂ}
    (hf : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume a b)
    (hw : IntervalIntegrable (fun x => ‖w x‖ ^ 2) volume a b)
    (hfw : IntervalIntegrable (fun x => conj (w x) * f x) volume a b)
    (horth : ∫ x in a..b, conj (w x) * f x = 0) :
    ∫ x in a..b, ‖f x‖ ^ 2 ≤ ∫ x in a..b, ‖f x + w x‖ ^ 2 := by
  have hre_i : IntervalIntegrable (fun x => reCLM (conj (w x) * f x)) volume a b :=
    ⟨reCLM.integrable_comp hfw.1, reCLM.integrable_comp hfw.2⟩
  have hre : ∫ x in a..b, reCLM (conj (w x) * f x) = 0 := by
    rw [reCLM.intervalIntegral_comp_comm hfw, horth, map_zero]
  have hpt : ∀ x, ‖f x + w x‖ ^ 2 = ‖f x‖ ^ 2 + ‖w x‖ ^ 2 + 2 * reCLM (conj (w x) * f x) :=
    fun x => by rw [reCLM_apply]; exact norm_add_sq_eq _ _
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (hf.add hw) (hre_i.const_mul 2),
    intervalIntegral.integral_add hf hw, intervalIntegral.integral_const_mul, hre, mul_zero,
    add_zero]
  linarith [intervalIntegral.integral_nonneg (μ := volume) hab (fun x _ => sq_nonneg ‖w x‖)]

lemma legProj_best {m : ℕ} {x₀ a : ℝ} {u : ℝ → ℂ} {p : Polynomial ℂ} (ha : 0 < a)
    (hu : ContinuousOn u (Icc x₀ (x₀ + a))) (hp : IsLegProj m x₀ a u p)
    (r : Polynomial ℂ) (hr : r.natDegree ≤ m) :
    ∫ x in x₀..x₀ + a, ‖u x - p.eval (x : ℂ)‖ ^ 2 ≤
      ∫ x in x₀..x₀ + a, ‖u x - r.eval (x : ℂ)‖ ^ 2 := by
  have hle : x₀ ≤ x₀ + a := by linarith
  have hpc : ∀ q : Polynomial ℂ, ContinuousOn (fun x : ℝ => q.eval (x : ℂ)) (Icc x₀ (x₀ + a)) :=
    fun q => (q.continuous.comp continuous_ofReal).continuousOn
  have hf : ContinuousOn (fun x => u x - p.eval (x : ℂ)) (Icc x₀ (x₀ + a)) := hu.sub (hpc p)
  have hw := hpc (p - r)
  have hq : (p - r).natDegree ≤ m := (Polynomial.natDegree_sub_le p r).trans (max_le hp.1 hr)
  have key := pyth hle (f := fun x => u x - p.eval (x : ℂ))
    (w := fun x => (p - r).eval (x : ℂ))
    ((hf.norm.pow 2).intervalIntegrable_of_Icc hle) ((hw.norm.pow 2).intervalIntegrable_of_Icc hle)
    (((continuous_conj.comp_continuousOn hw).mul hf).intervalIntegrable_of_Icc hle) (hp.2 _ hq)
  simpa only [Polynomial.eval_sub, sub_add_sub_cancel] using key

/-! ## Degree 0: the even reflection -/

/-- The integral over `[x₀, x₀ + 2a]` of a function that is `H` on the left half and `H`
reflected about `x₀ + a` on the right half. -/
lemma reflect_integral {x₀ a : ℝ} (ha : 0 < a) (G H : ℝ → ℝ)
    (h1 : ∀ x ∈ Ioo x₀ (x₀ + a), G x = H x)
    (h2 : ∀ x ∈ Ioo (x₀ + a) (x₀ + 2 * a), G x = H (2 * (x₀ + a) - x))
    (hH : IntervalIntegrable H volume x₀ (x₀ + a)) :
    ∫ x in x₀..x₀ + 2 * a, G x = 2 * ∫ x in x₀..x₀ + a, H x := by
  have hl1 : x₀ ≤ x₀ + a := by linarith
  have hl2 : x₀ + a ≤ x₀ + 2 * a := by linarith
  have e1 : 2 * (x₀ + a) - (x₀ + a) = x₀ + a := by ring
  have e2 : 2 * (x₀ + a) - x₀ = x₀ + 2 * a := by ring
  have e3 : 2 * (x₀ + a) - (x₀ + 2 * a) = x₀ := by ring
  have hR : IntervalIntegrable (fun x => H (2 * (x₀ + a) - x)) volume (x₀ + a) (x₀ + 2 * a) := by
    have := hH.comp_sub_left (2 * (x₀ + a))
    rw [e1, e2] at this
    exact this.symm
  have hG1 : IntervalIntegrable G volume x₀ (x₀ + a) :=
    hH.congr_uIoo fun x hx => by
      rw [uIoo_of_le hl1] at hx; exact (h1 x hx).symm
  have hG2 : IntervalIntegrable G volume (x₀ + a) (x₀ + 2 * a) :=
    hR.congr_uIoo fun x hx => by
      rw [uIoo_of_le hl2] at hx; exact (h2 x hx).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hG1 hG2, integral_congr_Ioo hl1 h1,
    integral_congr_Ioo hl2 h2, intervalIntegral.integral_comp_sub_left, e1, e3]
  ring

theorem projPoincare_zero : ProjPoincare 0 (π ^ 2) := by
  unfold ProjPoincare
  intro x₀ a u p ha hu hp
  obtain ⟨K, hK⟩ := hu
  have hle : x₀ ≤ x₀ + a := by linarith
  have hφ : LipschitzWith 1 (fun x : ℝ => x₀ + a - |x - (x₀ + a)|) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      rw [show x₀ + a - |x - (x₀ + a)| - (x₀ + a - |y - (x₀ + a)|) =
        |y - (x₀ + a)| - |x - (x₀ + a)| by ring]
      refine (abs_abs_sub_abs_le _ _).trans (le_of_eq ?_)
      rw [show y - (x₀ + a) - (x - (x₀ + a)) = -(x - y) by ring, abs_neg]
  have hmaps : MapsTo (fun x : ℝ => x₀ + a - |x - (x₀ + a)|) (Icc x₀ (x₀ + 2 * a))
      (Icc x₀ (x₀ + a)) := by
    intro x hx
    simp only [mem_Icc] at hx ⊢
    have h1 : |x - (x₀ + a)| ≤ a := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨by linarith, by linarith [abs_nonneg (x - (x₀ + a))]⟩
  set v : ℝ → ℂ := fun x => u (x₀ + a - |x - (x₀ + a)|) with hv_def
  have hv : LipschitzOnWith (K * 1) v (Icc x₀ (x₀ + 2 * a)) :=
    hK.comp hφ.lipschitzOnWith hmaps
  have hper : v x₀ = v (x₀ + 2 * a) := by
    simp only [hv_def]
    rw [show x₀ - (x₀ + a) = -a by ring, show x₀ + 2 * a - (x₀ + a) = a by ring, abs_neg]
  have W := periodic_wirtinger (L := 2 * a) (by positivity) ⟨_, hv⟩ hper
  set c : ℂ := ((2 * a : ℝ) : ℂ)⁻¹ * ∫ y in x₀..x₀ + 2 * a, v y with hc
  -- the left half: v = u; the right half: v = u reflected
  have hvl : ∀ x ∈ Ioo x₀ (x₀ + a), v x = u x := fun x hx => by
    simp only [hv_def]
    rw [abs_of_neg (by linarith [hx.2])]
    congr 1; ring
  have hvr : ∀ x ∈ Ioo (x₀ + a) (x₀ + 2 * a), v x = u (2 * (x₀ + a) - x) := fun x hx => by
    simp only [hv_def]
    rw [abs_of_pos (by linarith [hx.1])]
    congr 1; ring
  have hdl : ∀ x ∈ Ioo x₀ (x₀ + a), deriv v x = deriv u x := fun x hx => by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hvl y hy
  have hdr : ∀ x ∈ Ioo (x₀ + a) (x₀ + 2 * a),
      deriv v x = -deriv u (2 * (x₀ + a) - x) := fun x hx => by
    rw [← deriv_comp_const_sub]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hvr y hy
  have hucont : ContinuousOn u (Icc x₀ (x₀ + a)) := hK.continuousOn
  have I1 : ∫ x in x₀..x₀ + 2 * a, ‖v x - c‖ ^ 2 = 2 * ∫ x in x₀..x₀ + a, ‖u x - c‖ ^ 2 :=
    reflect_integral ha _ _ (fun x hx => by simp only [hvl x hx])
      (fun x hx => by simp only [hvr x hx])
      (((hucont.sub continuousOn_const).norm.pow 2).intervalIntegrable_of_Icc hle)
  have I2 : ∫ x in x₀..x₀ + 2 * a, ‖deriv v x‖ ^ 2 = 2 * ∫ x in x₀..x₀ + a, ‖deriv u x‖ ^ 2 :=
    reflect_integral ha _ _ (fun x hx => by simp only [hdl x hx])
      (fun x hx => by simp only [hdr x hx, norm_neg]) (lip_deriv_sq_ii hle hK)
  rw [I1, I2] at W
  have hbest := legProj_best ha hucont hp (Polynomial.C c) (by simp)
  simp only [Polynomial.eval_C] at hbest
  have e : (2 * a / (2 * π)) ^ 2 = a ^ 2 / π ^ 2 := by
    rw [mul_div_mul_left a π two_ne_zero, div_pow]
  rw [e] at W
  linarith

/-! ## Degree 1: subtract the chord -/

theorem projPoincare_one : ProjPoincare 1 (4 * π ^ 2) := by
  unfold ProjPoincare
  intro x₀ a u p ha hu hp
  obtain ⟨K, hK⟩ := hu
  have hle : x₀ ≤ x₀ + a := by linarith
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  set s : ℂ := (u (x₀ + a) - u x₀) / (a : ℂ) with hs
  set ℓ : ℝ → ℂ := fun x => u x₀ + s * ((x : ℂ) - x₀) with hℓ_def
  set g : ℝ → ℂ := fun x => u x - ℓ x with hg_def
  have hℓd : ∀ x, HasDerivAt ℓ s x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ) - x₀) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).sub_const (x₀ : ℂ)
    have h2 := (h1.const_mul s).const_add (u x₀)
    rw [mul_one] at h2
    exact h2
  have hℓl : ∀ x y, dist (ℓ x) (ℓ y) ≤ ‖s‖ * dist x y := fun x y => by
    rw [dist_eq_norm, Real.dist_eq, show ℓ x - ℓ y = s * ((x - y : ℝ) : ℂ) by
      simp only [hℓ_def]; push_cast; ring, norm_mul, norm_real, Real.norm_eq_abs]
  have hg : LipschitzOnWith (Real.toNNReal (K + ‖s‖)) g (Icc x₀ (x₀ + a)) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy => by
      rw [dist_eq_norm, show g x - g y = (u x - u y) - (ℓ x - ℓ y) by simp only [hg_def]; ring]
      refine (norm_sub_le _ _).trans ?_
      rw [← dist_eq_norm, ← dist_eq_norm, add_mul]
      exact add_le_add (hK.dist_le_mul x hx y hy) (hℓl x y)
  have hg0 : g x₀ = 0 := by simp [hg_def, hℓ_def]
  have hga : g (x₀ + a) = 0 := by
    simp only [hg_def, hℓ_def, hs]
    rw [ofReal_add, add_sub_cancel_left, div_mul_cancel₀ _ ha']
    ring
  have W := periodic_wirtinger ha ⟨_, hg⟩ (hg0.trans hga.symm)
  set gb : ℂ := (a : ℂ)⁻¹ * ∫ y in x₀..x₀ + a, g y with hgb
  -- step A: Π₁u is no worse than the degree-1 polynomial ℓ + ḡ
  have hA := legProj_best ha hK.continuousOn hp
    (Polynomial.C s * Polynomial.X + Polynomial.C (u x₀ - s * x₀ + gb))
    Polynomial.natDegree_linear_le
  have eA : ∀ x : ℝ, u x - (Polynomial.C s * Polynomial.X +
      Polynomial.C (u x₀ - s * x₀ + gb)).eval (x : ℂ) = g x - gb := fun x => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      hg_def, hℓ_def]
    ring
  simp only [eA] at hA
  -- step B: |g'| ≤ |u' − s| pointwise
  have hus : ∀ x ∈ Ioo x₀ (x₀ + a), ‖deriv u x - s‖ ≤ K + ‖s‖ := fun x hx => by
    linarith [norm_sub_le (deriv u x) s, lip_deriv_bound hK hx]
  have hus_ii : IntervalIntegrable (fun x => ‖deriv u x - s‖ ^ 2) volume x₀ (x₀ + a) :=
    ii_of_bound hle ((((measurable_deriv u).sub_const s).norm.pow_const 2).aestronglyMeasurable)
      ((K + ‖s‖) ^ 2) fun x hx => by
        rw [norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (hus x hx) 2
  have hB : ∫ x in x₀..x₀ + a, ‖deriv g x‖ ^ 2 ≤ ∫ x in x₀..x₀ + a, ‖deriv u x - s‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hle (lip_deriv_sq_ii hle hg) hus_ii fun x _ => ?_
    by_cases hd : DifferentiableAt ℝ u x
    · refine le_of_eq ?_
      rw [show deriv g x = deriv u x - s from (hd.hasDerivAt.sub (hℓd x)).deriv]
    · have e : (fun y => g y + ℓ y) = u := funext fun y => by simp [hg_def]
      have hgd : ¬ DifferentiableAt ℝ g x := fun hg' => hd (by
        rw [← e]; exact hg'.add (hℓd x).differentiableAt)
      rw [deriv_zero_of_not_differentiableAt hgd, norm_zero, zero_pow two_ne_zero]
      positivity
  -- step C: ∫ |u' − s|² ≤ ∫ |u'|², s being the mean of u'
  have hdi := ac_deriv_ii (lip_ac hle hK)
  have hsa : (a : ℂ) * s = u (x₀ + a) - u x₀ := by rw [hs]; field_simp
  have hC := pyth hle (f := fun x => deriv u x - s) (w := fun _ => s) hus_ii
    intervalIntegrable_const ((hdi.sub intervalIntegrable_const).const_mul _) (by
      show ∫ x in x₀..x₀ + a, conj s * (deriv u x - s) = 0
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hdi
        intervalIntegrable_const, ac_ftc (lip_ac hle hK), intervalIntegral.integral_const,
        add_sub_cancel_left, real_smul, hsa, sub_self, mul_zero])
  simp only [sub_add_cancel] at hC
  have e : a ^ 2 / (4 * π ^ 2) = (a / (2 * π)) ^ 2 := by rw [div_pow, mul_pow]; norm_num
  rw [e]
  have hK2 : 0 ≤ (a / (2 * π)) ^ 2 := sq_nonneg _
  calc ∫ x in x₀..x₀ + a, ‖u x - p.eval (x : ℂ)‖ ^ 2
      ≤ ∫ x in x₀..x₀ + a, ‖g x - gb‖ ^ 2 := hA
    _ ≤ (a / (2 * π)) ^ 2 * ∫ x in x₀..x₀ + a, ‖deriv g x‖ ^ 2 := W
    _ ≤ (a / (2 * π)) ^ 2 * ∫ x in x₀..x₀ + a, ‖deriv u x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hB.trans hC) hK2

/-! ## The constant π² is attained -/

theorem not_projPoincare_zero : ¬ ProjPoincare 0 (π ^ 2 + 1 / 100) := by
  intro H
  have hc : ContDiff ℝ 1 (fun x : ℝ => (Real.cos x : ℂ)) :=
    ofRealCLM.contDiff.comp Real.contDiff_cos
  obtain ⟨K, hK⟩ := hc.contDiffOn.exists_lipschitzOnWith (s := Icc (0 : ℝ) (0 + π))
    (by decide) (convex_Icc _ _) isCompact_Icc
  have hleg : IsLegProj 0 0 π (fun x : ℝ => (Real.cos x : ℂ)) 0 := by
    refine ⟨by simp, fun q hq => ?_⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hq]
    simp only [Polynomial.eval_C, Polynomial.eval_zero, sub_zero, zero_add]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, _root_.integral_cos]
    simp
  have hd : deriv (fun x : ℝ => (Real.cos x : ℂ)) = fun x => -((Real.sin x : ℝ) : ℂ) :=
    funext fun x => ((Real.hasDerivAt_cos x).ofReal_comp).deriv.trans (ofReal_neg _)
  have i1 : ∫ x in (0 : ℝ)..π, ‖(Real.cos x : ℂ) - Polynomial.eval (x : ℂ) 0‖ ^ 2 = π / 2 := by
    simp only [Polynomial.eval_zero, sub_zero, norm_real, Real.norm_eq_abs, sq_abs]
    rw [_root_.integral_cos_sq]; simp
  have i2 : ∫ x in (0 : ℝ)..π, ‖deriv (fun x : ℝ => (Real.cos x : ℂ)) x‖ ^ 2 = π / 2 := by
    simp only [hd, norm_neg, norm_real, Real.norm_eq_abs, sq_abs]
    rw [_root_.integral_sin_sq]; simp
  have h := H 0 π _ 0 Real.pi_pos ⟨K, hK⟩ hleg
  simp only [zero_add] at h
  rw [i1, i2] at h
  have hpi := Real.pi_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  nlinarith

end Karman.Wake.Poinc

#print axioms Karman.Wake.Poinc.periodic_wirtinger
#print axioms Karman.Wake.Poinc.projPoincare_zero
#print axioms Karman.Wake.Poinc.projPoincare_one
#print axioms Karman.Wake.Poinc.not_projPoincare_zero
