import Karman.VKappa
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Trial fields supported inside Ω are dense in V_κ

Module B of `notes/lean/kernel-weak-spec.md`.

* B1. For a trial field ψ (`LipSol`) and t > 1 the dilation ψ_t x = ψ (t⁻¹ • x) is a trial field whose
  topological support lies in {radius ≥ t} ⊆ Ω (`LipSol.dil`, `tsupport_dil_sub_Ω`). Its derivatives are
  ∂_i ψ_t (x) = t⁻¹ (∂_i ψ)(t⁻¹ x) at every point (`partialD_dil`).
* B2. `toVκ κ ψ_t → toVκ κ ψ` as t → 1⁺ (`tendsto_dilT`), through the L² continuity of dilation on L²(ℝ²)
  (`tendsto_dil_L2`), proved by approximating with a continuous compactly supported function.
* B3. `eq_zero_of_inner_interior`: an element of V_κ orthogonal to every trial field supported inside Ω is 0.

No citation is used. A fact used on the way: a trial field has zero derivative at every point off Ω
(`LipSol.fderiv_off`), since it vanishes on the closed unit disc, a convex set with nonempty interior.
-/

noncomputable section
namespace Karman.Wake
namespace VK
open MeasureTheory Set Filter Function
open scoped Topology ComplexConjugate

/-! ## L² continuity of dilation -/

lemma finrank_point : Module.finrank ℝ Point = 2 := by simp

/-- Change of variables for the dilation: ∫ F (t⁻¹ • x) dx = t² ∫ F. -/
lemma integral_dil (F : Point → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x, F (t⁻¹ • x) = t ^ 2 * ∫ x, F x := by
  rw [Measure.integral_comp_smul, finrank_point, smul_eq_mul, inv_pow, inv_inv,
    abs_of_pos (pow_pos ht 2)]

lemma int_sq_of_memLp {f : Point → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun x => ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm hf.1).1 hf

lemma memLp_dil {f : Point → ℂ} (hf : MemLp f 2 volume) {t : ℝ} (ht : t ≠ 0) :
    MemLp (fun x => f (t⁻¹ • x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => f (t⁻¹ • x)) volume :=
    hf.1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ht))
  exact (memLp_two_iff_integrable_sq_norm hm).2 ((int_sq_of_memLp hf).comp_smul (inv_ne_zero ht))

lemma memLp_of_bdd {g : Point → ℂ} (hi : Integrable g) {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) :
    MemLp g 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hi.1).2
    (Integrable.mono' (hi.norm.const_mul C) (hi.1.norm.pow 2) (ae_of_all _ fun x => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

lemma sq_add₃_le (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

lemma sq_add_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Dilation is L²-continuous at t = 1 on continuous compactly supported functions. -/
lemma tendsto_dil_cont {h : Point → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) :
    Tendsto (fun t : ℝ => ∫ x, ‖h (t⁻¹ • x) - h x‖ ^ 2) (𝓝[>] 1) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨R₀, hR₀⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Point)
  set R := max R₀ 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : tsupport h ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hzero : ∀ y : Point, R < ‖y‖ → h y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hy' => by
      have := hR hy'
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
  set B := Metric.closedBall (0 : Point) (2 * R)
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := 𝓝[>] (1 : ℝ)) (F := fun t : ℝ => fun x => ‖h (t⁻¹ • x) - h x‖ ^ 2)
    (f := fun _ => (0 : ℝ)) (B.indicator fun _ => (2 * C) ^ 2) ?meas ?bound ?int ?lim
  · simpa using key
  · exact Eventually.of_forall fun t => (by fun_prop : Continuous fun x => ‖h (t⁻¹ • x) - h x‖ ^ 2).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with t ht
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have h1 : ‖h (t⁻¹ • x) - h x‖ ≤ 2 * C := by
        have := norm_sub_le (h (t⁻¹ • x)) (h x)
        linarith [hC (t⁻¹ • x), hC x]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · rw [indicator_of_notMem hx]
      have hx' : 2 * R < ‖x‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 : h x = 0 := hzero x (by linarith)
      have h2 : h (t⁻¹ • x) = 0 := by
        refine hzero _ ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
        rw [lt_inv_mul_iff₀ ht0]
        nlinarith [ht.2]
      simp [h1, h2]
  · exact (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      continuous_const.continuousOn).integrable_indicator measurableSet_closedBall
  · refine Eventually.of_forall fun x => ?_
    have h0 : ContinuousAt (fun t : ℝ => t⁻¹ • x) 1 :=
      (continuousAt_inv₀ one_ne_zero).smul continuousAt_const
    have hca : ContinuousAt (fun t : ℝ => ‖h (t⁻¹ • x) - h x‖ ^ 2) 1 :=
      ((ContinuousAt.comp (f := fun t : ℝ => t⁻¹ • x) hc.continuousAt h0).sub
        continuousAt_const).norm.pow 2
    simpa using hca.tendsto.mono_left nhdsWithin_le_nhds

/-- **L² continuity of dilation.** For g ∈ L²(ℝ²), ∫ ‖g (t⁻¹ • x) − g x‖² dx → 0 as t → 1⁺. -/
theorem tendsto_dil_L2 {g : Point → ℂ} (hg : MemLp g 2 volume) :
    Tendsto (fun t : ℝ => ∫ x, ‖g (t⁻¹ • x) - g x‖ ^ 2) (𝓝[>] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hg' : MemLp g (ENNReal.ofReal 2) volume := by simpa using hg
  obtain ⟨h, hs, hle, hc, hh2⟩ :=
    hg'.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) two_pos (ε := ε / 30) (by positivity)
  simp only [Real.rpow_two] at hle
  have hh : MemLp h 2 volume := by simpa using hh2
  set D : Point → ℂ := fun x => g x - h x with hD
  have hDm : MemLp D 2 volume := hg.sub hh
  have hDi := int_sq_of_memLp hDm
  have hcont := (tendsto_order.1 (tendsto_dil_cont hc hs)).2 (ε / 6) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2), hcont] with t ht htc
  have ht0 : 0 < t := by linarith [ht.1]
  have hHi : Integrable (fun x => ‖h (t⁻¹ • x) - h x‖ ^ 2) := by
    have hcs : HasCompactSupport (fun x => h (t⁻¹ • x) - h x) :=
      (hs.comp_smul (inv_ne_zero ht0.ne')).sub hs
    refine (by fun_prop : Continuous fun x => ‖h (t⁻¹ • x) - h x‖ ^ 2).integrable_of_hasCompactSupport
      (hcs.mono fun x hx hx0 => hx (by simp [hx0]))
  have hDti : Integrable (fun x => ‖D (t⁻¹ • x)‖ ^ 2) := hDi.comp_smul (inv_ne_zero ht0.ne')
  have hnn : 0 ≤ ∫ x, ‖g (t⁻¹ • x) - g x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hle2 : ∫ x, ‖g (t⁻¹ • x) - g x‖ ^ 2 ≤
      ∫ x, 3 * (‖D (t⁻¹ • x)‖ ^ 2 + ‖h (t⁻¹ • x) - h x‖ ^ 2 + ‖D x‖ ^ 2) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (((hDti.add hHi).add hDi).const_mul 3) (ae_of_all _ fun x => ?_)
    have e : g (t⁻¹ • x) - g x = (g (t⁻¹ • x) - h (t⁻¹ • x)) + (h (t⁻¹ • x) - h x) + (h x - g x) := by
      ring
    simp only [hD]
    rw [e, norm_sub_rev (g x)]
    exact sq_add₃_le _ _ _
  have heq : ∫ x, 3 * (‖D (t⁻¹ • x)‖ ^ 2 + ‖h (t⁻¹ • x) - h x‖ ^ 2 + ‖D x‖ ^ 2) =
      3 * (t ^ 2 * (∫ x, ‖D x‖ ^ 2) + (∫ x, ‖h (t⁻¹ • x) - h x‖ ^ 2) + ∫ x, ‖D x‖ ^ 2) := by
    have i1 : Integrable (fun x => ‖D (t⁻¹ • x)‖ ^ 2 + ‖h (t⁻¹ • x) - h x‖ ^ 2) := hDti.add hHi
    have hdil : ∫ x, ‖D (t⁻¹ • x)‖ ^ 2 = t ^ 2 * ∫ x, ‖D x‖ ^ 2 :=
      integral_dil (fun x => ‖D x‖ ^ 2) ht0
    rw [integral_const_mul, integral_add i1 hDi, integral_add hDti hHi, hdil]
  have hD' : ∫ x, ‖D x‖ ^ 2 ≤ ε / 30 := hle
  have hD0 : 0 ≤ ∫ x, ‖D x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have : t ^ 2 * (∫ x, ‖D x‖ ^ 2) ≤ 4 * (ε / 30) :=
    mul_le_mul ht2 hD' hD0 (by norm_num)
  linarith

/-- The same with the factor t⁻¹ of the chain rule. -/
theorem tendsto_dil_L2_scaled {g : Point → ℂ} (hg : MemLp g 2 volume) :
    Tendsto (fun t : ℝ => ∫ x, ‖(t⁻¹ : ℂ) * g (t⁻¹ • x) - g x‖ ^ 2) (𝓝[>] 1) (𝓝 0) := by
  have hI := tendsto_dil_L2 hg
  have hc : Tendsto (fun t : ℝ => (1 - t⁻¹) ^ 2) (𝓝[>] 1) (𝓝 0) := by
    have hca : ContinuousAt (fun t : ℝ => (1 - t⁻¹) ^ 2) 1 :=
      (continuousAt_const.sub (continuousAt_inv₀ one_ne_zero)).pow 2
    simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => 2 * (∫ x, ‖g (t⁻¹ • x) - g x‖ ^ 2) +
      2 * (1 - t⁻¹) ^ 2 * (∫ x, ‖g x‖ ^ 2)) (𝓝[>] 1) (𝓝 0) := by
    simpa using (hI.const_mul 2).add ((hc.const_mul 2).mul_const (∫ x, ‖g x‖ ^ 2))
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  have ht0 : 0 < t := by linarith
  have hgi : Integrable (fun x => ‖g x‖ ^ 2) := int_sq_of_memLp hg
  have hdi : Integrable (fun x => ‖g (t⁻¹ • x) - g x‖ ^ 2) :=
    int_sq_of_memLp ((memLp_dil hg ht0.ne').sub hg)
  have hR : 2 * (∫ x, ‖g (t⁻¹ • x) - g x‖ ^ 2) + 2 * (1 - t⁻¹) ^ 2 * (∫ x, ‖g x‖ ^ 2) =
      ∫ x, (2 * ‖g (t⁻¹ • x) - g x‖ ^ 2 + 2 * (1 - t⁻¹) ^ 2 * ‖g x‖ ^ 2) := by
    rw [integral_add (hdi.const_mul 2) (hgi.const_mul _), integral_const_mul, integral_const_mul]
  rw [hR]
  have hint : Integrable (fun x => ‖(t⁻¹ : ℂ) * g (t⁻¹ • x) - g x‖ ^ 2) :=
    int_sq_of_memLp (((memLp_dil hg ht0.ne').const_mul (t⁻¹ : ℂ)).sub hg)
  have hn1 : ‖(t⁻¹ : ℂ)‖ ^ 2 ≤ 1 := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    have h0 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht.le
    have h00 : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
    nlinarith
  have hn2 : ‖(t⁻¹ : ℂ) - 1‖ ^ 2 = (1 - t⁻¹) ^ 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    ring
  have hpt : ∀ x, ‖(t⁻¹ : ℂ) * g (t⁻¹ • x) - g x‖ ^ 2 ≤
      2 * ‖g (t⁻¹ • x) - g x‖ ^ 2 + 2 * (1 - t⁻¹) ^ 2 * ‖g x‖ ^ 2 := by
    intro x
    have e : (t⁻¹ : ℂ) * g (t⁻¹ • x) - g x =
        (t⁻¹ : ℂ) * (g (t⁻¹ • x) - g x) + ((t⁻¹ : ℂ) - 1) * g x := by ring
    rw [e]
    refine (sq_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_pow, mul_pow, hn2]
    have h1 : ‖(t⁻¹ : ℂ)‖ ^ 2 * ‖g (t⁻¹ • x) - g x‖ ^ 2 ≤ ‖g (t⁻¹ • x) - g x‖ ^ 2 := by
      nlinarith [sq_nonneg ‖g (t⁻¹ • x) - g x‖]
    nlinarith [h1]
  exact integral_mono hint ((hdi.const_mul 2).add (hgi.const_mul _)) hpt

/-! ## B1: the dilation of a trial field -/

/-- The dilation x ↦ f (t⁻¹ • x). -/
def dil (t : ℝ) (f : Field ℂ) : Field ℂ := fun x => f (t⁻¹ • x)

lemma dil_radius (c : ℝ) (x : Point) : radius (c • x) = |c| * radius x := by
  unfold radius
  have : (c • x).1 ^ 2 + (c • x).2 ^ 2 = c ^ 2 * (x.1 ^ 2 + x.2 ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma dil_radius_cont : Continuous radius := by unfold radius; fun_prop

lemma support_dil_sub {f : Field ℂ} (hf : ∀ x, x ∉ Ω → f x = 0) {t : ℝ} (ht : 0 < t) :
    support (dil t f) ⊆ {x | t ≤ radius x} := by
  intro x hx
  by_contra hlt
  apply hx
  apply hf
  show ¬ 1 < radius (t⁻¹ • x)
  intro h1
  change 1 < radius (t⁻¹ • x) at h1
  rw [dil_radius, abs_of_pos (inv_pos.2 ht)] at h1
  have h2 := mul_lt_mul_of_pos_left h1 ht
  rw [mul_one, mul_inv_cancel_left₀ ht.ne'] at h2
  simp only [mem_setOf_eq, not_le] at hlt
  linarith

lemma tsupport_dil_sub {f : Field ℂ} (hf : ∀ x, x ∉ Ω → f x = 0) {t : ℝ} (ht : 0 < t) :
    tsupport (dil t f) ⊆ {x | t ≤ radius x} :=
  closure_minimal (support_dil_sub hf ht) (isClosed_le continuous_const dil_radius_cont)

/-- B1, support: for t > 1 the dilation is supported in {radius ≥ t} ⊆ Ω. -/
lemma tsupport_dil_sub_Ω {f : Field ℂ} (hf : ∀ x, x ∉ Ω → f x = 0) {t : ℝ} (ht : 1 < t) :
    tsupport (dil t f) ⊆ Ω := fun x hx =>
  lt_of_lt_of_le ht (tsupport_dil_sub hf (by linarith) hx)

/-- The derivative of the dilation, at every point. -/
lemma partialD_dil {t : ℝ} (ht : t ≠ 0) (f : Field ℂ) (i : Idx) (x : Point) :
    partialD i (dil t f) x = t⁻¹ • partialD i f (t⁻¹ • x) := by
  let e : Point ≃L[ℝ] Point := ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ (inv_ne_zero ht))
  have he : ∀ y, e y = t⁻¹ • y := fun y => rfl
  have hd : dil t f = f ∘ e := by funext y; simp [dil, he]
  unfold partialD
  rw [hd, e.comp_right_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he, he,
    map_smul]

lemma partialD_dil_apply {t : ℝ} (ht : t ≠ 0) (f : Field ℂ) (i k : Idx) (x : Point) :
    partialD i (dil t f) x k = (t⁻¹ : ℂ) * partialD i f (t⁻¹ • x) k := by
  rw [partialD_dil ht, Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv]

lemma mem_Ω_iff (x : Point) : x ∈ Ω ↔ 1 < x.1 ^ 2 + x.2 ^ 2 := by
  show 1 < Real.sqrt _ ↔ _
  rw [Real.lt_sqrt zero_le_one, one_pow]

lemma convex_Ωc : Convex ℝ Ωᶜ := by
  intro a ha b hb μ ν hμ hν hμν
  simp only [mem_compl_iff, mem_Ω_iff, not_lt] at ha hb ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hν' : ν = 1 - μ := by linarith
  subst hν'
  nlinarith [mul_nonneg hμ hν, mul_nonneg (mul_nonneg hμ hν)
    (add_nonneg (sq_nonneg (a.1 - b.1)) (sq_nonneg (a.2 - b.2))),
    mul_le_mul_of_nonneg_left ha hμ, mul_le_mul_of_nonneg_left hb hν]

lemma zero_mem_interior_Ωc : (0 : Point) ∈ interior Ωᶜ := by
  have hsub : {x : Point | radius x < 1} ⊆ Ωᶜ := fun x hx => by
    simp only [mem_compl_iff, Ω, mem_setOf_eq, not_lt]; exact (mem_setOf_eq ▸ hx).le
  refine interior_maximal hsub (isOpen_lt dil_radius_cont continuous_const) ?_
  show radius 0 < 1
  simp [radius]

/-- A trial field has zero derivative at every point off Ω: it vanishes on the closed unit disc,
a convex set with nonempty interior, so its derivative within the disc, which is 0, is unique. -/
lemma LipSol.fderiv_off {f : Field ℂ} (hf : LipSol f) {y : Point} (hy : y ∉ Ω) :
    fderiv ℝ f y = 0 := by
  by_cases hd : DifferentiableAt ℝ f y
  · have hu : UniqueDiffWithinAt ℝ Ωᶜ y :=
      uniqueDiffWithinAt_convex convex_Ωc ⟨0, zero_mem_interior_Ωc⟩ (subset_closure hy)
    have h0 : HasFDerivWithinAt f (0 : Point →L[ℝ] Idx → ℂ) Ωᶜ y :=
      (hasFDerivWithinAt_const (0 : Idx → ℂ) y Ωᶜ).congr (fun x hx => hf.2.2.1 x hx) (hf.2.2.1 y hy)
    exact hu.eq hd.hasFDerivAt.hasFDerivWithinAt h0
  · exact fderiv_zero_of_not_differentiableAt hd

/-- The divergence of a trial field vanishes almost everywhere on the whole plane. -/
lemma LipSol.div_ae {f : Field ℂ} (hf : LipSol f) :
    ∀ᵐ x ∂(volume : Measure Point), partialD 0 f x 0 + partialD 1 f x 1 = 0 := by
  have h := hf.2.2.2
  rw [dx, ae_restrict_iff' isOpen_Ω.measurableSet] at h
  filter_upwards [h] with x hx
  by_cases hxΩ : x ∈ Ω
  · exact hx hxΩ
  · simp [partialD, hf.fderiv_off hxΩ]

/-- B1: the dilation of a trial field by t > 1 is a trial field. -/
theorem LipSol.dilate {f : Field ℂ} (hf : LipSol f) {t : ℝ} (ht : 1 < t) : LipSol (dil t f) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨C, hC⟩ := hf.1
  refine ⟨⟨C * ‖t⁻¹‖₊, hC.comp (lipschitzWith_smul t⁻¹)⟩, hf.2.1.comp_smul (inv_ne_zero ht0.ne'),
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_dil_sub_Ω hf.2.2.1 ht h), ?_⟩
  have h2 : ∀ᵐ x ∂(volume : Measure Point),
      partialD 0 f (t⁻¹ • x) 0 + partialD 1 f (t⁻¹ • x) 1 = 0 :=
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ht0.ne')).ae hf.div_ae
  refine ae_restrict_of_ae ?_
  filter_upwards [h2] with x hx
  rw [partialD_dil_apply ht0.ne', partialD_dil_apply ht0.ne', ← mul_add, hx, mul_zero]

lemma LipSol.dil_hasCompactSupport {f : Field ℂ} (hf : LipSol f) {t : ℝ} (ht : 1 < t) :
    HasCompactSupport (dil t f) := (hf.dilate ht).2.1

/-! ## B2: continuity of the dilation in V_κ -/

section
variable (κ : ℝ)

/-- The dilated trial field, as an element of `TestSol κ` (ψ itself for t ≤ 1). -/
def dilT (t : ℝ) (ψ : TestSol κ) : TestSol κ :=
  if h : 1 < t then TestSol.mk κ (dil t ψ.val) (ψ.lip.dilate h) else ψ

lemma dilT_val {t : ℝ} (ht : 1 < t) (ψ : TestSol κ) : (dilT κ t ψ).val = dil t ψ.val := by
  simp only [dilT, dif_pos ht, TestSol.val_mk]

lemma tsupport_dilT {t : ℝ} (ht : 1 < t) (ψ : TestSol κ) : tsupport (dilT κ t ψ).val ⊆ Ω := by
  rw [dilT_val κ ht]; exact tsupport_dil_sub_Ω ψ.lip.2.2.1 ht

end

/-- The pointwise integrand bounding ‖ψ_t − ψ‖². -/
def dilInt (κ : ℝ) (f : Field ℂ) (t : ℝ) (x : Point) : ℝ :=
  ∑ i : Idx, ∑ k : Idx, ‖(t⁻¹ : ℂ) * partialD i f (t⁻¹ • x) k - partialD i f x k‖ ^ 2 +
    κ * ∑ k : Idx, ‖f (t⁻¹ • x) k - f x k‖ ^ 2

lemma LipSol.memLp_partialD {f : Field ℂ} (hf : LipSol f) (i k : Idx) :
    MemLp (fun x => partialD i f x k) 2 volume := by
  obtain ⟨C, hC⟩ := hf.bound_partialD
  exact memLp_of_bdd (hf.integrable_partialD i k) (hC i k)

lemma LipSol.memLp_comp {f : Field ℂ} (hf : LipSol f) (k : Idx) :
    MemLp (fun x => f x k) 2 volume := by
  obtain ⟨C, hC⟩ := hf.bound
  exact memLp_of_bdd (hf.integrable_comp k) (hC k)

lemma integrable_dilInt (κ : ℝ) {f : Field ℂ} (hf : LipSol f) {t : ℝ} (ht : t ≠ 0) :
    Integrable (dilInt κ f t) := by
  refine (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_).add
    ((integrable_finsetSum _ fun k _ => ?_).const_mul κ)
  · exact int_sq_of_memLp (((memLp_dil (hf.memLp_partialD i k) ht).const_mul (t⁻¹ : ℂ)).sub
      (hf.memLp_partialD i k))
  · exact int_sq_of_memLp ((memLp_dil (hf.memLp_comp k) ht).sub (hf.memLp_comp k))

lemma tendsto_integral_dilInt (κ : ℝ) {f : Field ℂ} (hf : LipSol f) :
    Tendsto (fun t => ∫ x, dilInt κ f t x) (𝓝[>] 1) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => ∑ i : Idx, ∑ k : Idx,
      (∫ x, ‖(t⁻¹ : ℂ) * partialD i f (t⁻¹ • x) k - partialD i f x k‖ ^ 2) +
      κ * ∑ k : Idx, (∫ x, ‖f (t⁻¹ • x) k - f x k‖ ^ 2)) (𝓝[>] 1) (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset Idx) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset Idx) fun k _ =>
        tendsto_dil_L2_scaled (hf.memLp_partialD i k)
    have h2 := (tendsto_finsetSum (Finset.univ : Finset Idx) fun k _ =>
      tendsto_dil_L2 (hf.memLp_comp k)).const_mul κ
    simpa using h1.add h2
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  have ht0 : t ≠ 0 := by positivity
  have hA : ∀ i k, Integrable
      (fun x => ‖(t⁻¹ : ℂ) * partialD i f (t⁻¹ • x) k - partialD i f x k‖ ^ 2) := fun i k =>
    int_sq_of_memLp (((memLp_dil (hf.memLp_partialD i k) ht0).const_mul (t⁻¹ : ℂ)).sub
      (hf.memLp_partialD i k))
  have hB : ∀ k, Integrable (fun x => ‖f (t⁻¹ • x) k - f x k‖ ^ 2) := fun k =>
    int_sq_of_memLp ((memLp_dil (hf.memLp_comp k) ht0).sub (hf.memLp_comp k))
  unfold dilInt
  rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hA i k)
      ((integrable_finsetSum _ fun k _ => hB k).const_mul κ),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hA i k), integral_const_mul,
    integral_finsetSum _ (fun k _ => hB k)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun k _ => hA i k)]

section
variable (κ : ℝ) [hκ : Fact (0 < κ)]

lemma dilInt_nonneg (f : Field ℂ) (t : ℝ) (x : Point) : 0 ≤ dilInt κ f t x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg hκ.out.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- ‖ψ_t − ψ‖²_{V_κ} ≤ ∫ dilInt, for t > 1. -/
lemma norm_sq_dilT_sub_le (ψ : TestSol κ) {t : ℝ} (ht : 1 < t) :
    ‖dilT κ t ψ - ψ‖ ^ 2 ≤ ∫ x, dilInt κ ψ.val t x := by
  have ht0 : t ≠ 0 := by positivity
  have hv : (dilT κ t ψ - ψ).val = dil t ψ.val - ψ.val := by
    rw [← dilT_val κ ht]; rfl
  have hl := ψ.lip
  have hld := hl.dilate ht
  rw [norm_sq_eq, hv]
  have hae : (fun x => ∑ i : Idx, ∑ k : Idx, ‖partialD i (dil t ψ.val - ψ.val) x k‖ ^ 2 +
      κ * ∑ k : Idx, ‖(dil t ψ.val - ψ.val) x k‖ ^ 2) =ᵐ[dx] dilInt κ ψ.val t := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hl.ae_diff, hld.ae_diff] with x h1 h2
    have hs : ∀ i, partialD i (dil t ψ.val - ψ.val) x = partialD i (dil t ψ.val) x - partialD i ψ.val x :=
      fun i => congrArg (fun L => L (axis i)) (h2.hasFDerivAt.sub h1.hasFDerivAt).fderiv
    simp only [dilInt, hs, Pi.sub_apply, partialD_dil_apply ht0]
    rfl
  rw [integral_congr_ae hae]
  exact setIntegral_le_integral (integrable_dilInt κ hl ht0)
    (ae_of_all _ fun x => dilInt_nonneg κ ψ.val t x)

/-- **B2.** `toVκ κ ψ_t → toVκ κ ψ` in V_κ as t → 1⁺. -/
theorem tendsto_dilT (ψ : TestSol κ) :
    Tendsto (fun t => toVκ κ (dilT κ t ψ)) (𝓝[>] 1) (𝓝 (toVκ κ ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hR := tendsto_integral_dilInt κ ψ.lip
  have hs : Tendsto (fun t => Real.sqrt (∫ x, dilInt κ ψ.val t x)) (𝓝[>] 1) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hR
    rw [Real.sqrt_zero] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  have e : toVκ κ (dilT κ t ψ) - toVκ κ ψ = toVκ κ (dilT κ t ψ - ψ) :=
    (UniformSpace.Completion.coe_sub _ _).symm
  rw [e, norm_toVκ, ← Real.sqrt_sq (norm_nonneg (dilT κ t ψ - ψ))]
  exact Real.sqrt_le_sqrt (norm_sq_dilT_sub_le κ ψ ht)

/-- **B3.** An element of V_κ orthogonal to every trial field supported inside Ω is zero. -/
theorem eq_zero_of_inner_interior (w : Vκ κ)
    (h : ∀ ψ : TestSol κ, tsupport ψ.val ⊆ Ω → inner ℂ (toVκ κ ψ) w = 0) : w = 0 := by
  have hall : ∀ ψ : TestSol κ, inner ℂ (toVκ κ ψ) w = 0 := by
    intro ψ
    have hlim : Tendsto (fun t => inner ℂ (toVκ κ (dilT κ t ψ)) w) (𝓝[>] 1)
        (𝓝 (inner ℂ (toVκ κ ψ) w)) :=
      (tendsto_dilT κ ψ).inner tendsto_const_nhds
    have hev : (fun t => inner ℂ (toVκ κ (dilT κ t ψ)) w) =ᶠ[𝓝[>] 1] fun _ => (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      exact h _ (tsupport_dilT κ ht ψ)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  have hd : DenseRange (toVκ κ) := UniformSpace.Completion.denseRange_coe
  have hw : ∀ v : Vκ κ, inner ℂ v w = 0 := fun v =>
    hd.induction_on v (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hall
  exact inner_self_eq_zero.1 (hw w)

end

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.eq_zero_of_inner_interior
