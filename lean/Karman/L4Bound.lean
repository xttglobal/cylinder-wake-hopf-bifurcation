import Karman.VKappa
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The L⁴ inequality on test fields (`notes/lean/l4-spec.md`)

For a test field u ∈ `TestSol κ` (Lipschitz, compact support, zero off Ω):

  ∫_Ω |u|⁴ ≤ ½ (∫_Ω |u|²)(∫_Ω |∇u|²),   hence  ∫_Ω |u|⁴ ≤ ‖u‖⁴_{V_κ} / (8κ),

where |u|² = Σ_k ‖u_k‖² and |∇u|² = Σ_{i,k} ‖∂_i u_k‖².

Route (elementary, Ladyzhenskaya's inequality):
1. one dimension: φ Lipschitz, φ = 0 off (a, b) ⇒ φ(t)² ≤ ∫_a^b |φ||φ'| (FTC for the absolutely
   continuous φ², from both ends);
2. two dimensions: f Lipschitz with compact support ⇒ ∫ f⁴ ≤ (∫|f||∂₁f|)(∫|f||∂₂f|)
   (the two slice bounds depend on different variables; Fubini), then Cauchy–Schwarz and AM–GM;
3. f = |u|, with |∂_i f| ≤ |∂_i u| a.e. and ∂f = 0 off Ω (f ≥ 0 has a minimum where it vanishes).
-/

noncomputable section
namespace Karman.Wake
namespace L4
open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal Interval

/-! ## 1. One dimension -/

section OneDim

variable {φ : ℝ → ℝ} {K : ℝ≥0}

lemma intervalIntegrable_absMulDeriv (hφ : LipschitzWith K φ) (c d : ℝ) :
    IntervalIntegrable (fun s => |φ s| * |deriv φ s|) volume c d := by
  have hac : AbsolutelyContinuousOnInterval φ c d :=
    (hφ.lipschitzOnWith (s := uIcc c d)).absolutelyContinuousOnInterval
  exact hac.intervalIntegrable_deriv.abs.continuousOn_mul hφ.continuous.abs.continuousOn

lemma abs_sq_sub_le (hφ : LipschitzWith K φ) {c d : ℝ} (hcd : c ≤ d) :
    |φ d ^ 2 - φ c ^ 2| ≤ 2 * ∫ s in c..d, |φ s| * |deriv φ s| := by
  have hac : AbsolutelyContinuousOnInterval φ c d :=
    (hφ.lipschitzOnWith (s := uIcc c d)).absolutelyContinuousOnInterval
  have hftc := (hac.fun_mul hac).integral_deriv_eq_sub
  have hae : ∀ᵐ s ∂volume, s ∈ Ι c d →
      |deriv (fun y => φ y * φ y) s| = 2 * (|φ s| * |deriv φ s|) := by
    filter_upwards [hφ.ae_differentiableAt] with s hs _
    have hd : HasDerivAt (fun y => φ y * φ y) (deriv φ s * φ s + φ s * deriv φ s) s :=
      hs.hasDerivAt.mul hs.hasDerivAt
    rw [hd.deriv]
    have : deriv φ s * φ s + φ s * deriv φ s = 2 * (φ s * deriv φ s) := by ring
    rw [this, abs_mul, abs_mul, abs_two]
  calc |φ d ^ 2 - φ c ^ 2| = |∫ s in c..d, deriv (fun y => φ y * φ y) s| := by
        rw [hftc, pow_two, pow_two]
    _ ≤ ∫ s in c..d, |deriv (fun y => φ y * φ y) s| :=
        intervalIntegral.abs_integral_le_integral_abs hcd
    _ = ∫ s in c..d, 2 * (|φ s| * |deriv φ s|) := intervalIntegral.integral_congr_ae hae
    _ = 2 * ∫ s in c..d, |φ s| * |deriv φ s| := intervalIntegral.integral_const_mul _ _

/-- The one-dimensional lemma: a Lipschitz φ vanishing off (a, b) satisfies
φ(t)² ≤ ∫_a^b |φ||φ'| for every t. -/
theorem sq_le_integral_interval (hφ : LipschitzWith K φ) {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ s, s ∉ Ioo a b → φ s = 0) (t : ℝ) :
    φ t ^ 2 ≤ ∫ s in a..b, |φ s| * |deriv φ s| := by
  have hnn : 0 ≤ ∫ s in a..b, |φ s| * |deriv φ s| :=
    intervalIntegral.integral_nonneg hab fun s _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  by_cases ht : t ∈ Ioo a b
  · have ha : φ a = 0 := h0 a fun h => lt_irrefl a h.1
    have hb : φ b = 0 := h0 b fun h => lt_irrefl b h.2
    have h1 := abs_sq_sub_le hφ ht.1.le
    have h2 := abs_sq_sub_le hφ ht.2.le
    rw [ha] at h1
    rw [hb] at h2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_absMulDeriv hφ a t) (intervalIntegrable_absMulDeriv hφ t b)
    have e1 : |φ t ^ 2 - 0 ^ 2| = φ t ^ 2 := by simp
    have e2 : |0 ^ 2 - φ t ^ 2| = φ t ^ 2 := by simp
    rw [e1] at h1
    rw [e2] at h2
    linarith
  · rw [h0 t ht]
    simpa using hnn

/-- The one-dimensional lemma on the whole line. -/
theorem sq_le_integral (hφ : LipschitzWith K φ) {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ s, s ∉ Ioo a b → φ s = 0) (t : ℝ) :
    φ t ^ 2 ≤ ∫ s, |φ s| * |deriv φ s| := by
  have e : ∫ s in a..b, |φ s| * |deriv φ s| = ∫ s, |φ s| * |deriv φ s| := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
    rw [h0 s fun h => hs (Ioo_subset_Ioc_self h)]
    simp
  rw [← e]
  exact sq_le_integral_interval hφ hab h0 t

end OneDim

/-! ## 2. Two dimensions -/

section TwoDim

variable {f : Point → ℝ} {K : ℝ≥0}

lemma integrable_of_bdd_cpt {h : Point → ℝ} (hm : AEStronglyMeasurable h volume) {C : ℝ}
    (hb : ∀ x, |h x| ≤ C) {S : Set Point} (hS : IsCompact S) (h0 : ∀ x ∉ S, h x = 0) :
    Integrable h volume := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := S)
    (fun x hx => by by_contra hxS; exact hx (h0 x hxS))]
  exact IntegrableOn.of_bound hS.measure_lt_top hm.restrict C
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)

/-- The slice derivative in the first variable is `partialD 0` where `f` is differentiable. -/
lemma deriv_slice_fst {p : Point} (h : DifferentiableAt ℝ f p) :
    deriv (fun t => f (t, p.2)) p.1 = partialD 0 f p := by
  have hg : HasDerivAt (fun t : ℝ => ((t, p.2) : Point)) ((1, 0) : Point) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hc := h.hasFDerivAt.comp_hasDerivAt (x := p.1) hg
  rw [show (fun t => f (t, p.2)) = f ∘ (fun t : ℝ => ((t, p.2) : Point)) from rfl, hc.deriv]
  simp [partialD, axis]

/-- The slice derivative in the second variable is `partialD 1` where `f` is differentiable. -/
lemma deriv_slice_snd {p : Point} (h : DifferentiableAt ℝ f p) :
    deriv (fun t => f (p.1, t)) p.2 = partialD 1 f p := by
  have hg : HasDerivAt (fun t : ℝ => ((p.1, t) : Point)) ((0, 1) : Point) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hc := h.hasFDerivAt.comp_hasDerivAt (x := p.2) hg
  rw [show (fun t => f (p.1, t)) = f ∘ (fun t : ℝ => ((p.1, t) : Point)) from rfl, hc.deriv]
  simp [partialD, axis]

lemma exists_radius (hcs : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p : Point, R < |p.1| ∨ R < |p.2| → f p = 0 := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Point)
  refine ⟨max R 0, le_max_right _ _, fun p hp => image_eq_zero_of_notMem_tsupport fun hp' => ?_⟩
  have h1 := hR hp'
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs] at h1
  rcases hp with h | h
  · linarith [le_max_left |p.1| |p.2|, le_max_left R 0]
  · linarith [le_max_right |p.1| |p.2|, le_max_left R 0]

lemma partialD_bound (hf : LipschitzWith K f) (i : Idx) (p : Point) :
    |partialD i f p| ≤ K * ‖axis i‖ := by
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

lemma partialD_zero_of_notMem {p : Point} (hp : p ∉ tsupport f) (i : Idx) : partialD i f p = 0 := by
  have : fderiv ℝ f p = 0 := by
    by_contra h
    exact hp (support_fderiv_subset ℝ (mem_support.mpr h))
  simp [partialD, this]

lemma measurable_partialD_real (f : Point → ℝ) (i : Idx) : Measurable fun p => partialD i f p :=
  measurable_fderiv_apply_const ℝ f (axis i)

lemma bound_of_cpt (hf : LipschitzWith K f) (hcs : HasCompactSupport f) :
    ∃ M : ℝ, ∀ p, |f p| ≤ M := by
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hf.continuous
  exact ⟨M, fun p => by simpa [Real.norm_eq_abs] using hM p⟩

/-- |f| |∂ᵢ f| is integrable. -/
lemma integrable_absMul_partialD (hf : LipschitzWith K f) (hcs : HasCompactSupport f) (i : Idx) :
    Integrable (fun p => |f p| * |partialD i f p|) volume := by
  obtain ⟨M, hM⟩ := bound_of_cpt hf hcs
  refine integrable_of_bdd_cpt (C := M * (K * ‖axis i‖))
    ((hf.continuous.abs.measurable.mul
      (continuous_abs.measurable.comp (measurable_partialD_real f i))).aestronglyMeasurable)
    (fun p => ?_) hcs.isCompact (fun p hp => ?_)
  · rw [abs_mul, abs_abs, abs_abs]
    exact mul_le_mul (hM p) (partialD_bound hf i p) (abs_nonneg _)
      ((abs_nonneg _).trans (hM p))
  · rw [image_eq_zero_of_notMem_tsupport hp]
    simp

/-- (∂ᵢ f)² is integrable. -/
lemma integrable_partialD_sq (hf : LipschitzWith K f) (hcs : HasCompactSupport f) (i : Idx) :
    Integrable (fun p => partialD i f p ^ 2) volume := by
  refine integrable_of_bdd_cpt (C := (K * ‖axis i‖) ^ 2)
    (((measurable_partialD_real f i).pow_const 2).aestronglyMeasurable)
    (fun p => ?_) hcs.isCompact (fun p hp => by simp [partialD_zero_of_notMem hp i])
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (partialD_bound hf i p) 2

/-- The slice integrals as functions of the other variable. -/
def sliceA (f : Point → ℝ) (y : ℝ) : ℝ := ∫ s, |f (s, y)| * |deriv (fun t => f (t, y)) s|
def sliceB (f : Point → ℝ) (x : ℝ) : ℝ := ∫ s, |f (x, s)| * |deriv (fun t => f (x, t)) s|

lemma sq_le_sliceA (hf : LipschitzWith K f) (hcs : HasCompactSupport f) (p : Point) :
    f p ^ 2 ≤ sliceA f p.2 := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hcs
  have hl : LipschitzWith (K * 1) (fun t => f (t, p.2)) := hf.comp (LipschitzWith.prodMk_right p.2)
  have := sq_le_integral hl (a := -(R + 1)) (b := R + 1) (by linarith [abs_nonneg p.1])
    (fun s hs => hR (s, p.2) (Or.inl ?_)) p.1
  · exact this
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
    rcases hs with h | h
    · rw [abs_of_neg (by linarith [abs_nonneg p.1] : s < 0)]
      linarith [abs_nonneg p.1]
    · rw [abs_of_pos (by linarith [abs_nonneg p.1] : 0 < s)]
      linarith

lemma sq_le_sliceB (hf : LipschitzWith K f) (hcs : HasCompactSupport f) (p : Point) :
    f p ^ 2 ≤ sliceB f p.1 := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hcs
  have hl : LipschitzWith (K * 1) (fun t => f (p.1, t)) := hf.comp (LipschitzWith.prodMk_left p.1)
  have := sq_le_integral hl (a := -(R + 1)) (b := R + 1) (by linarith)
    (fun s hs => hR (p.1, s) (Or.inr ?_)) p.2
  · exact this
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
    rcases hs with h | h
    · rw [abs_of_neg (by linarith : s < 0)]
      linarith
    · rw [abs_of_pos (by linarith : 0 < s)]
      linarith

lemma ae_slice_fst (hf : LipschitzWith K f) :
    (fun p : Point => |f p| * |deriv (fun t => f (t, p.2)) p.1|) =ᵐ[volume]
      fun p => |f p| * |partialD 0 f p| := by
  filter_upwards [hf.ae_differentiableAt] with p hp
  rw [deriv_slice_fst hp]

lemma ae_slice_snd (hf : LipschitzWith K f) :
    (fun p : Point => |f p| * |deriv (fun t => f (p.1, t)) p.2|) =ᵐ[volume]
      fun p => |f p| * |partialD 1 f p| := by
  filter_upwards [hf.ae_differentiableAt] with p hp
  rw [deriv_slice_snd hp]

lemma integral_sliceA (hf : LipschitzWith K f) (hcs : HasCompactSupport f) :
    Integrable (sliceA f) volume ∧
      ∫ y, sliceA f y = ∫ p, |f p| * |partialD 0 f p| := by
  have hint : Integrable (fun p : Point => |f p| * |deriv (fun t => f (t, p.2)) p.1|)
      ((volume : Measure ℝ).prod volume) :=
    (integrable_absMul_partialD hf hcs 0).congr (ae_slice_fst hf).symm
  refine ⟨hint.integral_prod_right, ?_⟩
  have e := integral_prod_symm _ hint
  rw [show (∫ y, sliceA f y) = ∫ y, ∫ x, |f (x, y)| * |deriv (fun t => f (t, y)) x| from rfl,
    ← e]
  exact integral_congr_ae (ae_slice_fst hf)

lemma integral_sliceB (hf : LipschitzWith K f) (hcs : HasCompactSupport f) :
    Integrable (sliceB f) volume ∧
      ∫ x, sliceB f x = ∫ p, |f p| * |partialD 1 f p| := by
  have hint : Integrable (fun p : Point => |f p| * |deriv (fun t => f (p.1, t)) p.2|)
      ((volume : Measure ℝ).prod volume) :=
    (integrable_absMul_partialD hf hcs 1).congr (ae_slice_snd hf).symm
  refine ⟨hint.integral_prod_left, ?_⟩
  have e := integral_prod _ hint
  rw [show (∫ x, sliceB f x) = ∫ x, ∫ y, |f (x, y)| * |deriv (fun t => f (x, t)) y| from rfl,
    ← e]
  exact integral_congr_ae (ae_slice_snd hf)

lemma integrable_pow_four (hf : LipschitzWith K f) (hcs : HasCompactSupport f) :
    Integrable (fun p => f p ^ 4) volume := by
  have h0 : (fun x : ℝ => x ^ 4) 0 = 0 := by norm_num
  have hc : HasCompactSupport ((fun x : ℝ => x ^ 4) ∘ f) := hcs.comp_left h0
  have hco : Continuous ((fun x : ℝ => x ^ 4) ∘ f) := (continuous_pow 4).comp hf.continuous
  exact hco.integrable_of_hasCompactSupport (μ := (volume : Measure Point)) hc

/-- Ladyzhenskaya's product form: ∫ f⁴ ≤ (∫ |f||∂₁f|)(∫ |f||∂₂f|), for f Lipschitz with
compact support on ℝ², with ∂ᵢ the coordinate partial derivatives (`partialD 0`, `partialD 1`). -/
theorem integral_pow_four_le_mul (hf : LipschitzWith K f) (hcs : HasCompactSupport f) :
    ∫ p, f p ^ 4 ≤ (∫ p, |f p| * |partialD 0 f p|) * ∫ p, |f p| * |partialD 1 f p| := by
  obtain ⟨hAi, hAe⟩ := integral_sliceA hf hcs
  obtain ⟨hBi, hBe⟩ := integral_sliceB hf hcs
  have hpt : ∀ p : Point, f p ^ 4 ≤ sliceB f p.1 * sliceA f p.2 := by
    intro p
    have e : f p ^ 4 = f p ^ 2 * f p ^ 2 := by ring
    rw [e]
    exact mul_le_mul (sq_le_sliceB hf hcs p) (sq_le_sliceA hf hcs p) (sq_nonneg _)
      ((sq_nonneg _).trans (sq_le_sliceB hf hcs p))
  have hprod : Integrable (fun p : Point => sliceB f p.1 * sliceA f p.2)
      ((volume : Measure ℝ).prod volume) := hBi.mul_prod hAi
  calc ∫ p, f p ^ 4 ≤ ∫ p : Point, sliceB f p.1 * sliceA f p.2 :=
        integral_mono (integrable_pow_four hf hcs) hprod hpt
    _ = (∫ x, sliceB f x) * ∫ y, sliceA f y := integral_prod_mul _ _
    _ = _ := by rw [hAe, hBe, mul_comm]

/-- Cauchy–Schwarz, squared: (∫ |g||h|)² ≤ (∫ g²)(∫ h²). -/
lemma cs_sq {g h : Point → ℝ} (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    (∫ p, |g p| * |h p|) ^ 2 ≤ (∫ p, g p ^ 2) * ∫ p, h p ^ 2 := by
  have hg' : MemLp (fun p => |g p|) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]; simpa only [Real.norm_eq_abs] using hg.norm
  have hh' : MemLp (fun p => |h p|) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]; simpa only [Real.norm_eq_abs] using hh.norm
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure Point))
    Real.HolderConjugate.two_two (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ => abs_nonneg _) hg' hh'
  have e1 : ∀ p, |g p| ^ (2 : ℝ) = g p ^ 2 := fun p => by rw [Real.rpow_two, sq_abs]
  have e2 : ∀ p, |h p| ^ (2 : ℝ) = h p ^ 2 := fun p => by rw [Real.rpow_two, sq_abs]
  simp only [e1, e2] at H
  have hX : 0 ≤ ∫ p, g p ^ 2 := integral_nonneg fun p => sq_nonneg _
  have hY : 0 ≤ ∫ p, h p ^ 2 := integral_nonneg fun p => sq_nonneg _
  have hL : 0 ≤ ∫ p, |g p| * |h p| :=
    integral_nonneg fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc (∫ p, |g p| * |h p|) ^ 2
      ≤ ((∫ p, g p ^ 2) ^ (1 / 2 : ℝ) * (∫ p, h p ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hL H 2
    _ = (∫ p, g p ^ 2) * ∫ p, h p ^ 2 := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY]

lemma memLp_partialD (hf : LipschitzWith K f) (hcs : HasCompactSupport f) (i : Idx) :
    MemLp (fun p => partialD i f p) 2 volume :=
  (memLp_two_iff_integrable_sq (measurable_partialD_real f i).aestronglyMeasurable).2
    (integrable_partialD_sq hf hcs i)

/-- Ladyzhenskaya's inequality on ℝ²: ∫ f⁴ ≤ ½ (∫ f²)(∫ (∂₁f)² + ∫ (∂₂f)²) for f Lipschitz with
compact support. -/
theorem integral_pow_four_le (hf : LipschitzWith K f) (hcs : HasCompactSupport f) :
    ∫ p, f p ^ 4 ≤ 1 / 2 * (∫ p, f p ^ 2) *
      ((∫ p, partialD 0 f p ^ 2) + ∫ p, partialD 1 f p ^ 2) := by
  have hfL : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hcs
  have h1 := cs_sq hfL (memLp_partialD hf hcs 0)
  have h2 := cs_sq hfL (memLp_partialD hf hcs 1)
  set P1 := ∫ p, |f p| * |partialD 0 f p|
  set P2 := ∫ p, |f p| * |partialD 1 f p|
  set F := ∫ p, f p ^ 2
  set G1 := ∫ p, partialD 0 f p ^ 2
  set G2 := ∫ p, partialD 1 f p ^ 2
  have hP1 : 0 ≤ P1 := integral_nonneg fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hP2 : 0 ≤ P2 := integral_nonneg fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hF : 0 ≤ F := integral_nonneg fun p => sq_nonneg _
  have hG1 : 0 ≤ G1 := integral_nonneg fun p => sq_nonneg _
  have hG2 : 0 ≤ G2 := integral_nonneg fun p => sq_nonneg _
  have hsq : (P1 * P2) ^ 2 ≤ (1 / 2 * F * (G1 + G2)) ^ 2 := by
    have hamgm : 0 ≤ F ^ 2 * (G1 - G2) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc (P1 * P2) ^ 2 = P1 ^ 2 * P2 ^ 2 := mul_pow _ _ _
      _ ≤ (F * G1) * (F * G2) := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hF hG1)
      _ ≤ (1 / 2 * F * (G1 + G2)) ^ 2 := by nlinarith [hamgm]
  have key : P1 * P2 ≤ 1 / 2 * F * (G1 + G2) :=
    (pow_le_pow_iff_left₀ (mul_nonneg hP1 hP2) (by positivity) two_ne_zero).1 hsq
  exact (integral_pow_four_le_mul hf hcs).trans key

end TwoDim

/-! ## 3. Test fields -/

section Fields

open VK

/-- The Euclidean norm map ℂ² → EuclideanSpace ℂ (Fin 2), as a real continuous linear map. -/
def eL : (Idx → ℂ) →L[ℝ] EuclideanSpace ℂ Idx :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx => ℂ)).symm.toContinuousLinearMap

lemma eL_norm_sq (v : Idx → ℂ) : ‖eL v‖ ^ 2 = ∑ k : Idx, ‖v k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [eL]

/-- |u|(x) = (Σ_k ‖u_k(x)‖²)^{1/2}. -/
def nrm (u : Field ℂ) (x : Point) : ℝ := ‖eL (u x)‖

lemma nrm_sq (u : Field ℂ) (x : Point) : nrm u x ^ 2 = ∑ k : Idx, ‖u x k‖ ^ 2 := eL_norm_sq _

variable {u : Field ℂ}

lemma nrm_lip (hu : LipSol u) : ∃ K : ℝ≥0, LipschitzWith K (nrm u) := by
  obtain ⟨C, hC⟩ := hu.1
  exact ⟨1 * (‖eL‖₊ * C), lipschitzWith_one_norm.comp (eL.lipschitz.comp hC)⟩

lemma nrm_cpt (hu : LipSol u) : HasCompactSupport (nrm u) :=
  hu.2.1.comp_left (g := fun v => ‖eL v‖) (by simp)

lemma nrm_zero_off (hu : LipSol u) {x : Point} (hx : x ∉ Ω) : nrm u x = 0 := by
  simp [nrm, hu.2.2.1 x hx]

/-- Where |u| vanishes it is minimal, so its derivative vanishes. -/
lemma partialD_nrm_zero {x : Point} (h : nrm u x = 0) (i : Idx) : partialD i (nrm u) x = 0 := by
  have hmin : IsLocalMin (nrm u) x := Filter.Eventually.of_forall fun y => by
    rw [h]; exact norm_nonneg _
  simp [partialD, hmin.fderiv_eq_zero]

lemma abs_le_of_slopes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → ℝ}
    {w : ℝ → E} {a : ℝ} {v : E} (hg : HasDerivAt g a 0) (hw : HasDerivAt w v 0)
    (hle : ∀ t, |g t - g 0| ≤ ‖w t - w 0‖) : |a| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  refine le_of_tendsto_of_tendsto' hg.tendsto_slope_zero.norm hw.tendsto_slope_zero.norm
    fun t => ?_
  simp only [zero_add, norm_smul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hle t) (norm_nonneg _)

/-- |∂ᵢ|u||² ≤ Σ_k ‖∂ᵢu_k‖² where both are differentiable. -/
lemma partialD_nrm_sq_le {x : Point} (hux : DifferentiableAt ℝ u x)
    (hfx : DifferentiableAt ℝ (nrm u) x) (i : Idx) :
    partialD i (nrm u) x ^ 2 ≤ ∑ k : Idx, ‖partialD i u x k‖ ^ 2 := by
  have hγ : HasDerivAt (fun t : ℝ => x + t • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i)).const_add x
  have hγ0 : x = x + (0 : ℝ) • axis i := by simp
  have hg : HasDerivAt (nrm u ∘ fun t : ℝ => x + t • axis i) (partialD i (nrm u) x) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hfx.hasFDerivAt hγ hγ0
  have hw : HasDerivAt ((eL ∘ u) ∘ fun t : ℝ => x + t • axis i) (eL (partialD i u x)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (eL.hasFDerivAt.comp x hux.hasFDerivAt) hγ hγ0
  have hle := abs_le_of_slopes hg hw fun t => abs_norm_sub_norm_le _ _
  have := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rwa [sq_abs, eL_norm_sq] at this

lemma integrable_sum_sq (hu : LipSol u) :
    Integrable (fun x => ∑ k : Idx, ‖u x k‖ ^ 2) volume := by
  obtain ⟨K, hK⟩ := nrm_lip hu
  have hc : HasCompactSupport ((fun r : ℝ => r ^ 2) ∘ nrm u) := (nrm_cpt hu).comp_left (by simp)
  have hco : Continuous ((fun r : ℝ => r ^ 2) ∘ nrm u) := (continuous_pow 2).comp hK.continuous
  refine (hco.integrable_of_hasCompactSupport (μ := (volume : Measure Point)) hc).congr
    (ae_of_all _ fun x => ?_)
  exact nrm_sq u x

lemma integrable_sum_partialD_sq (hu : LipSol u) :
    Integrable (fun x => ∑ i : Idx, ∑ k : Idx, ‖partialD i u x k‖ ^ 2) volume := by
  obtain ⟨C, hC⟩ := hu.bound_partialD
  have hm : Measurable (fun x => ∑ i : Idx, ∑ k : Idx, ‖partialD i u x k‖ ^ 2) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      ((VK.measurable_partialD u i k).norm.pow_const 2)
  refine integrable_of_bdd_cpt (C := 4 * C ^ 2) hm.aestronglyMeasurable (fun x => ?_)
    hu.2.1.isCompact (fun x hx => by simp [(vanish hx).2])
  have hb : ∀ i k, ‖partialD i u x k‖ ^ 2 ≤ C ^ 2 := fun i k =>
    pow_le_pow_left₀ (norm_nonneg _) (hC i k x) 2
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_two]
  linarith [hb 0 0, hb 0 1, hb 1 0, hb 1 1]

/-- The L⁴ inequality for a Lipschitz trial field:
∫_Ω |u|⁴ ≤ ½ (∫_Ω |u|²)(∫_Ω |∇u|²), with |u|² = Σ_k ‖u_k‖², |∇u|² = Σ_{i,k} ‖∂ᵢu_k‖². -/
theorem l4_lipSol (hu : LipSol u) :
    ∫ x, (∑ k : Idx, ‖u x k‖ ^ 2) ^ 2 ∂dx ≤
      1 / 2 * (∫ x, ∑ k : Idx, ‖u x k‖ ^ 2 ∂dx) *
        ∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i u x k‖ ^ 2 ∂dx := by
  obtain ⟨K, hK⟩ := nrm_lip hu
  have hcs := nrm_cpt hu
  have e4 : ∫ x, (∑ k : Idx, ‖u x k‖ ^ 2) ^ 2 ∂dx = ∫ p, nrm u p ^ 4 := by
    have : ∀ x, (∑ k : Idx, ‖u x k‖ ^ 2) ^ 2 = nrm u x ^ 4 := fun x => by
      rw [← nrm_sq]; ring
    simp_rw [this]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [nrm_zero_off hu hx]
  have e2 : ∫ x, ∑ k : Idx, ‖u x k‖ ^ 2 ∂dx = ∫ p, nrm u p ^ 2 := by
    simp_rw [← nrm_sq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [nrm_zero_off hu hx]
  have hG : (∫ p, partialD 0 (nrm u) p ^ 2) + (∫ p, partialD 1 (nrm u) p ^ 2) ≤
      ∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i u x k‖ ^ 2 ∂dx := by
    rw [← integral_add (integrable_partialD_sq hK hcs 0) (integrable_partialD_sq hK hcs 1)]
    have eΩ : ∫ p, (partialD 0 (nrm u) p ^ 2 + partialD 1 (nrm u) p ^ 2) =
        ∫ p, (partialD 0 (nrm u) p ^ 2 + partialD 1 (nrm u) p ^ 2) ∂dx := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [partialD_nrm_zero (nrm_zero_off hu hx)]
    rw [eΩ]
    refine integral_mono_ae
      ((integrable_partialD_sq hK hcs 0).add (integrable_partialD_sq hK hcs 1)).restrict
      (integrable_sum_partialD_sq hu).restrict ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [hu.ae_diff, hK.ae_differentiableAt] with x h1 h2
    have b0 := partialD_nrm_sq_le h1 h2 0
    have b1 := partialD_nrm_sq_le h1 h2 1
    simp only [Fin.sum_univ_two] at b0 b1 ⊢
    linarith
  have hF : 0 ≤ ∫ p, nrm u p ^ 2 := integral_nonneg fun p => sq_nonneg _
  rw [e4, e2]
  exact (integral_pow_four_le hK hcs).trans
    (mul_le_mul_of_nonneg_left hG (mul_nonneg (by norm_num) hF))

variable (κ : ℝ) [hκ : Fact (0 < κ)]

omit hκ in
/-- The L⁴ inequality on `TestSol κ`: ∫_Ω |u|⁴ ≤ ½ (∫_Ω |u|²)(∫_Ω |∇u|²). -/
theorem l4_testSol (v : TestSol κ) :
    ∫ x, (∑ k : Idx, ‖v.val x k‖ ^ 2) ^ 2 ∂dx ≤
      1 / 2 * (∫ x, ∑ k : Idx, ‖v.val x k‖ ^ 2 ∂dx) *
        ∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i v.val x k‖ ^ 2 ∂dx :=
  l4_lipSol v.lip

/-- ‖v‖⁴_{L⁴(Ω)} ≤ ‖v‖⁴_{V_κ} / (8κ) on the trial fields. -/
theorem l4_testSol_norm (v : TestSol κ) :
    ∫ x, (∑ k : Idx, ‖v.val x k‖ ^ 2) ^ 2 ∂dx ≤ ‖v‖ ^ 4 / (8 * κ) := by
  have hk := hκ.out
  set F := ∫ x, ∑ k : Idx, ‖v.val x k‖ ^ 2 ∂dx
  set G := ∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i v.val x k‖ ^ 2 ∂dx
  have hGi : Integrable (fun x => ∑ i : Idx, ∑ k : Idx, ‖partialD i v.val x k‖ ^ 2) dx :=
    (integrable_sum_partialD_sq v.lip).restrict
  have hFi : Integrable (fun x => κ * ∑ k : Idx, ‖v.val x k‖ ^ 2) dx :=
    (integrable_sum_sq v.lip).restrict.const_mul κ
  have hn : ‖v‖ ^ 2 = G + κ * F := by
    rw [VK.norm_sq_eq κ v, integral_add hGi hFi, integral_const_mul]
  have hF : 0 ≤ F := integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : 0 ≤ G := integral_nonneg fun x =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : ‖v‖ ^ 4 = (G + κ * F) ^ 2 := by rw [← hn]; ring
  rw [h4, le_div_iff₀ (by positivity)]
  have hsq : 0 ≤ (G - κ * F) ^ 2 := sq_nonneg _
  have := l4_testSol κ v
  calc (∫ x, (∑ k : Idx, ‖v.val x k‖ ^ 2) ^ 2 ∂dx) * (8 * κ)
      ≤ 1 / 2 * F * G * (8 * κ) := mul_le_mul_of_nonneg_right this (by positivity)
    _ ≤ (G + κ * F) ^ 2 := by nlinarith [hsq]

end Fields

/-! ## 4. Control (must fail): the one-dimensional constant cannot be halved

The tent t ↦ max 0 (1 − |t|) is 1-Lipschitz, vanishes off (−1, 1), has value 1 at 0 and
∫_{−1}^{1} |φ||φ'| ≤ ∫_{−1}^{1} (1 − |s|) ds = 1; so φ(0)² ≤ ½ ∫|φ||φ'| is false for it, and the
one-dimensional lemma is sharp. -/

section Control

/-- The tent function. -/
def tent (s : ℝ) : ℝ := max 0 (1 - |s|)

lemma tent_lip : LipschitzWith (Real.toNNReal 1) tent := by
  refine LipschitzWith.of_dist_le' fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, one_mul, tent, tent, max_comm 0, max_comm 0]
  calc |max (1 - |x|) 0 - max (1 - |y|) 0| ≤ |(1 - |x|) - (1 - |y|)| :=
        abs_max_sub_max_le_abs _ _ _
    _ = |(|y| - |x|)| := by ring_nf
    _ ≤ |y - x| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |x - y| := abs_sub_comm _ _

lemma tent_off (s : ℝ) (hs : s ∉ Ioo (-1 : ℝ) 1) : tent s = 0 := by
  have : 1 ≤ |s| := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
    rcases hs with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  simp [tent, this]

lemma integral_one_sub_abs : ∫ s in (-1 : ℝ)..1, (1 - |s|) = 1 := by
  have hc : Continuous fun s : ℝ => 1 - |s| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ s in (-1 : ℝ)..0, (1 - |s|) = ∫ s in (-1 : ℝ)..0, (1 + s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    rw [abs_of_nonpos hs.2]; ring
  have e2 : ∫ s in (0 : ℝ)..1, (1 - |s|) = ∫ s in (0 : ℝ)..1, (1 - s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    rw [abs_of_nonneg hs.1]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => s) volume a b := fun a b =>
    continuous_id.intervalIntegrable a b
  rw [e1, e2, intervalIntegral.integral_add intervalIntegrable_const (hi _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (hi _ _),
    integral_id, integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const]
  norm_num

/-- Must fail: the one-dimensional lemma with the factor ½ in front of the integral is false. -/
theorem ctrl_sq_le_half_integral_false :
    ¬ ∀ φ : ℝ → ℝ, (∃ K : ℝ≥0, LipschitzWith K φ) → (∀ s, s ∉ Ioo (-1 : ℝ) 1 → φ s = 0) →
      ∀ t, φ t ^ 2 ≤ 1 / 2 * ∫ s in (-1 : ℝ)..1, |φ s| * |deriv φ s| := by
  intro H
  have h := H tent ⟨_, tent_lip⟩ tent_off 0
  have h0 : tent 0 = 1 := by simp [tent]
  have hd : ∀ s, |deriv tent s| ≤ 1 := fun s => by
    have := norm_deriv_le_of_lipschitz (x₀ := s) tent_lip
    simpa [Real.norm_eq_abs] using this
  have hb : ∫ s in (-1 : ℝ)..1, |tent s| * |deriv tent s| ≤ ∫ s in (-1 : ℝ)..1, (1 - |s|) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_absMulDeriv tent_lip _ _)
      ((by fun_prop : Continuous fun s : ℝ => 1 - |s|).intervalIntegrable _ _) fun s hs => ?_
    have hs' : |s| ≤ 1 := abs_le.2 ⟨hs.1, hs.2⟩
    have ht : |tent s| = 1 - |s| := by
      rw [tent, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    rw [ht]
    calc (1 - |s|) * |deriv tent s| ≤ (1 - |s|) * 1 :=
          mul_le_mul_of_nonneg_left (hd s) (by linarith)
      _ = 1 - |s| := mul_one _
  rw [h0] at h
  rw [integral_one_sub_abs] at hb
  linarith

end Control

/-! ## 5. Extension to V_κ

The trial field u ↦ (x ↦ u(x) ∈ ℂ² with the Euclidean norm) is a ℂ-linear map into
L⁴(Ω; ℂ²) with ‖u‖_{L⁴} ≤ (8κ)^{-1/4} ‖u‖_{V_κ}; it extends by density to a bounded linear map
on V_κ with the same bound. -/

section Extension

open VK

instance fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- ℂ² → EuclideanSpace ℂ (Fin 2), as a complex continuous linear map. -/
def eLc : (Idx → ℂ) →L[ℂ] EuclideanSpace ℂ Idx :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Idx => ℂ)).symm.toContinuousLinearMap

lemma eLc_norm (v : Idx → ℂ) : ‖eLc v‖ = ‖eL v‖ := rfl

/-- The field with values in ℂ² carrying the Euclidean norm. -/
def l4F (u : Field ℂ) (x : Point) : EuclideanSpace ℂ Idx := eLc (u x)

lemma memLp_l4F {u : Field ℂ} (hu : LipSol u) : MemLp (l4F u) 4 dx := by
  have hc : Continuous (l4F u) := eLc.continuous.comp hu.continuous
  have hcs : HasCompactSupport (l4F u) := hu.2.1.comp_left (g := eLc) (map_zero _)
  exact (hc.memLp_of_hasCompactSupport (μ := (volume : Measure Point)) hcs).restrict Ω

variable (κ : ℝ) [hκ : Fact (0 < κ)]

/-- The L⁴ map on the trial fields. -/
def toL4 : TestSol κ →ₗ[ℂ] Lp (EuclideanSpace ℂ Idx) 4 dx where
  toFun u := (memLp_l4F u.lip).toLp (l4F u.val)
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
    simp [l4F, map_add]
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
    simp [l4F, map_smul]

omit hκ in
lemma norm_toL4_pow (u : TestSol κ) :
    ‖toL4 κ u‖ ^ 4 = ∫ x, (∑ k : Idx, ‖u.val x k‖ ^ 2) ^ 2 ∂dx := by
  have hm := memLp_l4F u.lip
  have e4 : ((4 : ℝ≥0∞)).toReal = ((4 : ℕ) : ℝ) := by norm_num
  have hpt : ∀ x, ‖l4F u.val x‖ ^ ((4 : ℝ≥0∞)).toReal = (∑ k : Idx, ‖u.val x k‖ ^ 2) ^ 2 := by
    intro x
    rw [e4, Real.rpow_natCast, show ‖l4F u.val x‖ = ‖eL (u.val x)‖ from rfl,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, eL_norm_sq]
  have hX : 0 ≤ ∫ x, (∑ k : Idx, ‖u.val x k‖ ^ 2) ^ 2 ∂dx :=
    integral_nonneg fun x => sq_nonneg _
  show ‖hm.toLp (l4F u.val)‖ ^ 4 = _
  rw [Lp.norm_toLp, hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp_rw [hpt]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hX _), e4,
    Real.rpow_inv_natCast_pow hX (by norm_num)]

/-- The constant (8κ)^{-1/4}. -/
def cL4 : ℝ := ((8 * κ)⁻¹) ^ ((1 : ℝ) / 4)

lemma cL4_nonneg : 0 ≤ cL4 κ := Real.rpow_nonneg (inv_nonneg.2 (by linarith [hκ.out])) _

lemma cL4_pow : cL4 κ ^ 4 = (8 * κ)⁻¹ := by
  rw [cL4, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 (by linarith [hκ.out]))]
  norm_num

/-- ‖u‖_{L⁴(Ω)} ≤ (8κ)^{-1/4} ‖u‖_{V_κ} on the trial fields. -/
theorem norm_toL4_le (u : TestSol κ) : ‖toL4 κ u‖ ≤ cL4 κ * ‖u‖ := by
  have hk := hκ.out
  have h := l4_testSol_norm κ u
  rw [← norm_toL4_pow] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (cL4_nonneg κ) (norm_nonneg _)) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  rw [mul_pow, cL4_pow, mul_comm]
  rw [div_eq_mul_inv] at h
  exact h

/-- The inclusion of the trial fields into V_κ, as a linear map. -/
def incl : TestSol κ →ₗ[ℂ] Vκ κ :=
  (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := TestSol κ)).toLinearMap

lemma incl_apply (u : TestSol κ) : incl κ u = toVκ κ u := rfl

lemma denseRange_incl : DenseRange (incl κ) := by
  change DenseRange ((↑) : TestSol κ → UniformSpace.Completion (TestSol κ))
  exact UniformSpace.Completion.denseRange_coe

lemma norm_toL4_le_incl (u : TestSol κ) : ‖toL4 κ u‖ ≤ cL4 κ * ‖incl κ u‖ := by
  rw [incl_apply, norm_toVκ]
  exact norm_toL4_le κ u

/-- The L⁴ map on V_κ: the bounded extension of `toL4`. -/
def l4Vκ : Vκ κ →L[ℂ] Lp (EuclideanSpace ℂ Idx) 4 dx :=
  (toL4 κ).extendOfNorm (incl κ)

/-- On a trial field the extension is the field itself, as an element of L⁴(Ω; ℂ²). -/
theorem l4Vκ_toVκ (u : TestSol κ) : l4Vκ κ (toVκ κ u) = toL4 κ u :=
  LinearMap.extendOfNorm_eq (denseRange_incl κ) ⟨cL4 κ, norm_toL4_le_incl κ⟩ u

/-- ‖v‖_{L⁴(Ω)} ≤ (8κ)^{-1/4} ‖v‖_{V_κ} on all of V_κ. -/
theorem l4_Vκ (v : Vκ κ) : ‖l4Vκ κ v‖ ≤ cL4 κ * ‖v‖ := by
  have hop : ‖l4Vκ κ‖ ≤ cL4 κ :=
    LinearMap.opNorm_extendOfNorm_le (denseRange_incl κ) (cL4_nonneg κ) (norm_toL4_le_incl κ)
  calc ‖l4Vκ κ v‖ ≤ ‖l4Vκ κ‖ * ‖v‖ := (l4Vκ κ).le_opNorm v
    _ ≤ cL4 κ * ‖v‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)

end Extension

end L4
end Karman.Wake

#print axioms Karman.Wake.L4.sq_le_integral
#print axioms Karman.Wake.L4.integral_pow_four_le
#print axioms Karman.Wake.L4.l4_testSol
#print axioms Karman.Wake.L4.l4_testSol_norm
#print axioms Karman.Wake.L4.ctrl_sq_le_half_integral_false
#print axioms Karman.Wake.L4.l4Vκ_toVκ
#print axioms Karman.Wake.L4.l4_Vκ
