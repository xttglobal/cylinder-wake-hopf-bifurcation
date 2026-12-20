import Karman.VariationConcrete

/-!
# The frozen block is holomorphic in z

`frozenWae g l z = realW g l + 𝒯_ℂ(C(z) − C(l))`. From `baseHolo` (C(z)(x) holomorphic in z for a.e. x, uniformly
bounded on a disc), complex linearity of 𝒯_ℂ on essentially bounded fields, the bound ‖𝒯_ℂ(d)‖ ≤ 2√(8/κ)·ess-sup|d|
and the Cauchy remainder (`holo_taylor`), z ↦ 𝒯_ℂ(C(z) − C(l)) has complex derivative 𝒯_ℂ(∂_zC(z₀)) at every z₀
with |z₀ − l| < l/8; hence `frozenWae g l` is C¹ (indeed analytic) at every point of the closed disc of radius
.014 when l > 1 (`frozenWae_contDiffAt`). So `variation_concrete` loses its holomorphy hypothesis
(`variation_concrete_fields`).
-/

namespace Karman.Wake
open MeasureTheory Filter Metric
open scoped Topology

/-! ## `transOpAE` on essentially bounded fields -/

/-- Measurable and essentially bounded on Ω. -/
def EssB (b : Point → Idx → ℝ) : Prop := Measurable b ∧ ∃ B : ℝ, ∀ᵐ x ∂dx, ∀ k, |b x k| ≤ B

lemma essB_rep {b : Point → Idx → ℝ} (h : EssB b) :
    ∃ (b₀ : Point → Idx → ℝ) (hb₀ : Measurable b₀) (B₀ : ℝ) (hB₀ : ∀ x k, |b₀ x k| ≤ B₀),
      b₀ =ᵐ[dx] b ∧ transOpAE b = VK.transOp (rotKappa 1) b₀ hb₀ B₀ hB₀ := by
  obtain ⟨hm, B, hB⟩ := h
  have hm0 : Measurable ({x | ∀ k, |b x k| ≤ B}.indicator b) := hm.indicator (measurableSet_bounded hm B)
  have hbd : ∀ x k, |{x | ∀ k, |b x k| ≤ B}.indicator b x k| ≤ max B 0 := fun x k => by
    by_cases hx : x ∈ {x | ∀ k, |b x k| ≤ B}
    · rw [Set.indicator_of_mem hx]; exact (hx k).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx]; simp
  have hae : {x | ∀ k, |b x k| ≤ B}.indicator b =ᵐ[dx] b := by
    filter_upwards [hB] with x hx
    rw [Set.indicator_of_mem (show x ∈ {x | ∀ k, |b x k| ≤ B} from hx)]
  exact ⟨_, hm0, _, hbd, hae, transOpAE_eq hm hB hm0 hbd hae⟩

theorem transOpAE_add {b₁ b₂ : Point → Idx → ℝ} (h₁ : EssB b₁) (h₂ : EssB b₂) :
    transOpAE (b₁ + b₂) = transOpAE b₁ + transOpAE b₂ := by
  obtain ⟨c₁, hc₁, C₁, hC₁, e₁, t₁⟩ := essB_rep h₁
  obtain ⟨c₂, hc₂, C₂, hC₂, e₂, t₂⟩ := essB_rep h₂
  have hsm : Measurable (c₁ + c₂) := hc₁.add hc₂
  have hsB : ∀ x k, |(c₁ + c₂) x k| ≤ C₁ + C₂ := fun x k =>
    (abs_add_le _ _).trans (add_le_add (hC₁ x k) (hC₂ x k))
  have hae : c₁ + c₂ =ᵐ[dx] b₁ + b₂ := by
    filter_upwards [e₁, e₂] with x h1 h2
    simp only [Pi.add_apply, h1, h2]
  have hBs : ∀ᵐ x ∂dx, ∀ k, |(b₁ + b₂) x k| ≤ C₁ + C₂ := by
    filter_upwards [hae] with x hx k
    rw [← hx]; exact hsB x k
  rw [transOpAE_eq (h₁.1.add h₂.1) hBs hsm hsB hae, t₁, t₂,
    VK.transOp_add (rotKappa 1) hc₁ hc₂ hC₁ hC₂ hsm hsB]

theorem transOpAE_smul (c : ℝ) {b : Point → Idx → ℝ} (h : EssB b) :
    transOpAE (c • b) = (c : ℂ) • transOpAE b := by
  obtain ⟨b₀, hb₀, B₀, hB₀, e, t⟩ := essB_rep h
  have hm : Measurable (c • b₀) := hb₀.const_smul c
  have hB : ∀ x k, |(c • b₀) x k| ≤ |c| * B₀ := fun x k => by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB₀ x k) (abs_nonneg c)
  have hae : c • b₀ =ᵐ[dx] c • b := by
    filter_upwards [e] with x hx
    simp only [Pi.smul_apply, hx]
  have hBe : ∀ᵐ x ∂dx, ∀ k, |(c • b) x k| ≤ |c| * B₀ := by
    filter_upwards [hae] with x hx k
    rw [← hx]; exact hB x k
  rw [transOpAE_eq (h.1.const_smul c) hBe hm hB hae, t, VK.transOp_smul (rotKappa 1) c hb₀ hB₀ hm hB]

theorem norm_transOpAE_le {b : Point → Idx → ℝ} (hm : Measurable b) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ᵐ x ∂dx, ∀ k, |b x k| ≤ D) : ‖transOpAE b‖ ≤ Real.sqrt (8 / rotKappa 1) * D := by
  have hm0 : Measurable ({x | ∀ k, |b x k| ≤ D}.indicator b) := hm.indicator (measurableSet_bounded hm D)
  have hbd : ∀ x k, |{x | ∀ k, |b x k| ≤ D}.indicator b x k| ≤ D := fun x k => by
    by_cases hx : x ∈ {x | ∀ k, |b x k| ≤ D}
    · rw [Set.indicator_of_mem hx]; exact hx k
    · rw [Set.indicator_of_notMem hx]; simpa using hD
  have hae : {x | ∀ k, |b x k| ≤ D}.indicator b =ᵐ[dx] b := by
    filter_upwards [h] with x hx
    rw [Set.indicator_of_mem (show x ∈ {x | ∀ k, |b x k| ≤ D} from hx)]
  rw [transOpAE_eq hm h hm0 hbd hae, ← VK.βC_of_nonneg (rotKappa 1) hD]
  exact VK.norm_transOp_le (rotKappa 1) _ hm0 D hbd

/-! ## The complex transport on essentially bounded complex fields -/

/-- Measurable and essentially bounded complex field. -/
def EssBC (b : Point → Idx → ℂ) : Prop := Measurable b ∧ ∃ B : ℝ, ∀ᵐ x ∂dx, ∀ k, ‖b x k‖ ≤ B

lemma essB_re {b : Point → Idx → ℂ} (h : EssBC b) : EssB (fun x k => (b x k).re) := by
  obtain ⟨hm, B, hB⟩ := h
  refine ⟨measurable_pi_lambda _ fun k => Complex.measurable_re.comp ((measurable_pi_apply k).comp hm),
    B, ?_⟩
  filter_upwards [hB] with x hx k
  exact (Complex.abs_re_le_norm _).trans (hx k)

lemma essB_im {b : Point → Idx → ℂ} (h : EssBC b) : EssB (fun x k => (b x k).im) := by
  obtain ⟨hm, B, hB⟩ := h
  refine ⟨measurable_pi_lambda _ fun k => Complex.measurable_im.comp ((measurable_pi_apply k).comp hm),
    B, ?_⟩
  filter_upwards [hB] with x hx k
  exact (Complex.abs_im_le_norm _).trans (hx k)

lemma essB_smul (c : ℝ) {b : Point → Idx → ℝ} (h : EssB b) : EssB (c • b) := by
  obtain ⟨hm, B, hB⟩ := h
  refine ⟨hm.const_smul c, |c| * B, ?_⟩
  filter_upwards [hB] with x hx k
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hx k) (abs_nonneg c)

lemma essBC_add {b₁ b₂ : Point → Idx → ℂ} (h₁ : EssBC b₁) (h₂ : EssBC b₂) : EssBC (b₁ + b₂) := by
  obtain ⟨hm₁, B₁, hB₁⟩ := h₁
  obtain ⟨hm₂, B₂, hB₂⟩ := h₂
  refine ⟨hm₁.add hm₂, B₁ + B₂, ?_⟩
  filter_upwards [hB₁, hB₂] with x h1 h2 k
  exact (norm_add_le _ _).trans (add_le_add (h1 k) (h2 k))

lemma essBC_smul (w : ℂ) {b : Point → Idx → ℂ} (h : EssBC b) : EssBC (w • b) := by
  obtain ⟨hm, B, hB⟩ := h
  refine ⟨hm.const_smul w, ‖w‖ * B, ?_⟩
  filter_upwards [hB] with x hx k
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hx k) (norm_nonneg w)

theorem transOpCAE_add {b₁ b₂ : Point → Idx → ℂ} (h₁ : EssBC b₁) (h₂ : EssBC b₂) :
    transOpCAE (b₁ + b₂) = transOpCAE b₁ + transOpCAE b₂ := by
  have hr : (fun x k => ((b₁ + b₂) x k).re) = (fun x k => (b₁ x k).re) + (fun x k => (b₂ x k).re) := by
    funext x k; simp
  have hi : (fun x k => ((b₁ + b₂) x k).im) = (fun x k => (b₁ x k).im) + (fun x k => (b₂ x k).im) := by
    funext x k; simp
  unfold transOpCAE
  rw [hr, hi, transOpAE_add (essB_re h₁) (essB_re h₂), transOpAE_add (essB_im h₁) (essB_im h₂), smul_add]
  abel

theorem transOpCAE_smul (w : ℂ) {b : Point → Idx → ℂ} (h : EssBC b) :
    transOpCAE (w • b) = w • transOpCAE b := by
  set Re : Point → Idx → ℝ := fun x k => (b x k).re
  set Im : Point → Idx → ℝ := fun x k => (b x k).im
  have hr : (fun x k => ((w • b) x k).re) = w.re • Re + (-w.im) • Im := by
    funext x k; simp [Re, Im, Complex.mul_re]; ring
  have hi : (fun x k => ((w • b) x k).im) = w.re • Im + w.im • Re := by
    funext x k; simp [Re, Im, Complex.mul_im] <;> ring
  have eR := essB_re h
  have eI := essB_im h
  unfold transOpCAE
  rw [hr, hi, transOpAE_add (essB_smul _ eR) (essB_smul _ eI), transOpAE_add (essB_smul _ eI) (essB_smul _ eR),
    transOpAE_smul _ eR, transOpAE_smul _ eI, transOpAE_smul _ eI, transOpAE_smul _ eR]
  set A := transOpAE Re
  set B := transOpAE Im
  have h1 : (w.re : ℂ) + Complex.I * w.im = w := by rw [mul_comm]; exact Complex.re_add_im w
  have h2 : -(w.im : ℂ) + Complex.I * w.re = w * Complex.I := by
    conv_rhs => rw [← Complex.re_add_im w]
    rw [add_mul, mul_assoc, Complex.I_mul_I]; ring
  calc (w.re : ℂ) • A + ((-w.im : ℝ) : ℂ) • B + Complex.I • ((w.re : ℂ) • B + (w.im : ℂ) • A)
      = ((w.re : ℂ) + Complex.I * w.im) • A + (-(w.im : ℂ) + Complex.I * w.re) • B := by
        simp only [add_smul, smul_add, mul_smul, neg_smul, Complex.ofReal_neg]; abel
    _ = w • (A + Complex.I • B) := by rw [h1, h2, smul_add, smul_smul]

theorem transOpCAE_comb {b₁ b₂ b₃ : Point → Idx → ℂ} (h₁ : EssBC b₁) (h₂ : EssBC b₂) (h₃ : EssBC b₃)
    (w : ℂ) : transOpCAE (b₁ - b₂ - w • b₃) = transOpCAE b₁ - transOpCAE b₂ - w • transOpCAE b₃ := by
  have e : b₁ - b₂ - w • b₃ = b₁ + ((-1 : ℂ) • b₂ + (-w) • b₃) := by
    funext x k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, transOpCAE_add h₁ (essBC_add (essBC_smul _ h₂) (essBC_smul _ h₃)),
    transOpCAE_add (essBC_smul _ h₂) (essBC_smul _ h₃), transOpCAE_smul _ h₂, transOpCAE_smul _ h₃]
  simp only [neg_smul, one_smul]
  abel

theorem norm_transOpCAE_le {d : Point → Idx → ℂ} (hm : Measurable d) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ᵐ x ∂dx, ∀ k, ‖d x k‖ ≤ D) : ‖transOpCAE d‖ ≤ 2 * (Real.sqrt (8 / rotKappa 1) * D) := by
  obtain ⟨hr, -⟩ := essB_re ⟨hm, D, h⟩
  obtain ⟨hi, -⟩ := essB_im ⟨hm, D, h⟩
  have h1 := norm_transOpAE_le hr hD (by
    filter_upwards [h] with x hx k; exact (Complex.abs_re_le_norm _).trans (hx k))
  have h2 := norm_transOpAE_le hi hD (by
    filter_upwards [h] with x hx k; exact (Complex.abs_im_le_norm _).trans (hx k))
  unfold transOpCAE
  calc _ ≤ ‖transOpAE (fun x k => (d x k).re)‖ + ‖Complex.I • transOpAE (fun x k => (d x k).im)‖ :=
        norm_add_le _ _
    _ ≤ _ := by rw [norm_smul, Complex.norm_I, one_mul]; linarith

/-! ## The derivative -/

lemma aemeasurable_derivFieldC {l R M : ℝ} (hH : BaseHolo l R M) {z₀ : ℂ} (hz : z₀ ∈ ball (l : ℂ) R) :
    AEMeasurable (fun x (k : Idx) => deriv (fun z => Base.baseFlowC z x k) z₀) volume := by
  set q : ℕ → Point → Idx → ℂ := fun n x k =>
    ((n : ℂ) + 1) * (Base.baseFlowC (z₀ + ((n : ℂ) + 1)⁻¹) x k - Base.baseFlowC z₀ x k) with hq_def
  have hq : ∀ n, AEMeasurable (q n) volume := fun n =>
    (measurable_pi_lambda _ fun k =>
      (measurable_const.mul (((measurable_pi_apply k).comp (measurable_baseFlowC _)).sub
        ((measurable_pi_apply k).comp (measurable_baseFlowC _))))).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae' hq ?_
  have h0 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Complex.ofReal_zero] at this
    refine this.congr fun n => ?_
    simp
  have hseq : Tendsto (fun n : ℕ => z₀ + ((n : ℂ) + 1)⁻¹) atTop (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_const_nhds (x := z₀)).add h0
    · have hn : ((n : ℂ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
      simpa using hn
  filter_upwards [hH] with x hx
  refine tendsto_pi_nhds.2 fun k => ?_
  have hda : HasDerivAt (fun z => Base.baseFlowC z x k)
      (deriv (fun z => Base.baseFlowC z x k) z₀) z₀ :=
    ((hx k).1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hda).comp hseq
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, inv_inv, smul_eq_mul, hq_def]

/-- **Complex differentiability of the frozen difference block.** -/
theorem frozenC_differentiableAt {l R M : ℝ} (hR : 0 < R) (hH : BaseHolo l R M) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (l : ℂ) (R / 4)) :
    DifferentiableAt ℂ (fun z => transOpCAE (fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k)) z₀ := by
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hH.exists
    exact (norm_nonneg _).trans ((hx 0).2 (l : ℂ) (mem_ball_self hR))
  have hz₀R : z₀ ∈ ball (l : ℂ) R := ball_subset_ball (by linarith) hz₀
  have hz₀2 : z₀ ∈ ball (l : ℂ) (R / 2) := ball_subset_ball (by linarith) hz₀
  set G : ℂ → Point → Idx → ℂ := fun z x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k with hG
  have hGm : ∀ z, Measurable (G z) := fun z => measurable_pi_lambda _ fun k =>
    ((measurable_pi_apply k).comp (measurable_baseFlowC z)).sub
      ((measurable_pi_apply k).comp (measurable_baseFlowC (l : ℂ)))
  have hGe : ∀ z ∈ ball (l : ℂ) R, EssBC (G z) := fun z hz => by
    refine ⟨hGm z, 2 * M, ae_restrict_of_ae ?_⟩
    filter_upwards [hH] with x hx k
    refine (norm_sub_le _ _).trans ?_
    have := add_le_add ((hx k).2 z hz) ((hx k).2 (l : ℂ) (mem_ball_self hR))
    linarith
  have hAE := aemeasurable_derivFieldC hH hz₀R
  set D₀ := hAE.mk _ with hD₀
  have hD₀m : Measurable D₀ := hAE.measurable_mk
  have hD₀e : ∀ᵐ x ∂(volume : Measure Point), D₀ x = fun k => deriv (fun z => Base.baseFlowC z x k) z₀ :=
    hAE.ae_eq_mk.symm
  have hD₀B : EssBC D₀ := by
    refine ⟨hD₀m, M / (R / 2), ae_restrict_of_ae ?_⟩
    filter_upwards [hD₀e, hH] with x hx hxH k
    rw [hx]
    exact cauchy_half hR (hxH k).1 (hxH k).2 hz₀2
  set K := 8 * M / R ^ 2
  set Cs := 2 * Real.sqrt (8 / rotKappa 1)
  have hK0 : 0 ≤ K := by positivity
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨_, (?_ : HasDerivAt _ (transOpCAE D₀) z₀).hasFDerivAt⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0 < ε / (Cs * K + 1) := div_pos hε (by positivity)
  filter_upwards [ball_mem_nhds z₀ hδ, isOpen_ball.mem_nhds hz₀] with z hz hzl
  have hzR : z ∈ ball (l : ℂ) R := ball_subset_ball (by linarith) hzl
  have hcomb := transOpCAE_comb (hGe z hzR) (hGe z₀ hz₀R) hD₀B (z - z₀)
  change ‖transOpCAE (G z) - transOpCAE (G z₀) - (z - z₀) • transOpCAE D₀‖ ≤ ε * ‖z - z₀‖
  rw [← hcomb]
  have hbound : ∀ᵐ x ∂dx, ∀ k, ‖(G z - G z₀ - (z - z₀) • D₀) x k‖ ≤ K * ‖z - z₀‖ ^ 2 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hD₀e, hH] with x hx hxH k
    have ht := (holo_taylor hR (hxH k).1 (hxH k).2 hz₀ hzl).2
    have e : (G z - G z₀ - (z - z₀) • D₀) x k =
        Base.baseFlowC z x k - Base.baseFlowC z₀ x k - (z - z₀) * deriv (fun z => Base.baseFlowC z x k) z₀ := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hG, hx]; ring
    rw [e]; exact ht
  have hcm : Measurable (G z - G z₀ - (z - z₀) • D₀) := ((hGm z).sub (hGm z₀)).sub (hD₀m.const_smul _)
  have hn := norm_transOpCAE_le hcm (by positivity) hbound
  have hzz : ‖z - z₀‖ < ε / (Cs * K + 1) := by rw [← dist_eq_norm]; exact hz
  calc _ ≤ 2 * (Real.sqrt (8 / rotKappa 1) * (K * ‖z - z₀‖ ^ 2)) := hn
    _ = (Cs * K * ‖z - z₀‖) * ‖z - z₀‖ := by simp only [Cs]; ring
    _ ≤ ε * ‖z - z₀‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 : Cs * K * ‖z - z₀‖ ≤ Cs * K * (ε / (Cs * K + 1)) :=
          mul_le_mul_of_nonneg_left hzz.le (by positivity)
        have h2 : Cs * K * (ε / (Cs * K + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        linarith

/-- **The frozen block is C¹ in z on the closed disc of radius .014** (l > 1). -/
theorem frozenWae_contDiffAt (g : Point → Idx → ℝ) {l : ℝ} (hl : 1 < l) {z : ℂ}
    (hz : z ∈ closedBall (l : ℂ) 0.014) : ContDiffAt ℂ 1 (fun z => frozenWae g l z) z := by
  have hl0 : 0 < l := by linarith
  obtain ⟨M, hM⟩ := baseHolo (half_pos hl0) (half_lt_self hl0)
  have hd : DifferentiableOn ℂ
      (fun z => transOpCAE (fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k))
      (ball (l : ℂ) (l / 2 / 4)) := fun w hw =>
    (frozenC_differentiableAt (half_pos hl0) hM hw).differentiableWithinAt
  have hzb : z ∈ ball (l : ℂ) (l / 2 / 4) := by
    rw [mem_closedBall] at hz; rw [mem_ball]; linarith
  have hc := (hd.contDiffOn isOpen_ball (n := 1)).contDiffAt (isOpen_ball.mem_nhds hzb)
  exact contDiffAt_const.add (hc.const_smul (1 : ℂ) |>.congr_of_eventuallyEq
    (Eventually.of_forall fun w => by simp))

/-- `variation_concrete` with the holomorphy of the frozen block discharged by `frozenWae_contDiffAt`. -/
theorem variation_concrete_fields (TA : TrialData.TrialArchive) (g : ℝ → Point → Idx → ℝ)
    (h : ∀ l ∈ J, ∃ (g' : ℝ → Point → Idx → ℝ) (u : Set ℝ),
      (∀ s, Measurable (g s)) ∧ (∀ s, Measurable (g' s)) ∧ (∀ s, ∃ B, ∀ x k, |g s x k| ≤ B) ∧
      (∀ s, ∃ B, ∀ x k, |g' s x k| ≤ B) ∧ u ∈ 𝓝 l ∧
      (∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k,
        |g s' x k - g s x k - (s' - s) * g' s x k| ≤ ε * |s' - s|) ∧
      (∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k, |g' s' x k - g' s x k| ≤ ε) ∧
      Integrable (fun x => (innerSet.indicator (g' l) x 0 ^ 2 + innerSet.indicator (g' l) x 1 ^ 2) ^ 2) dx ∧
      ∫ x, (innerSet.indicator (g' l) x 0 ^ 2 + innerSet.indicator (g' l) x 1 ^ 2) ^ 2 ∂dx ≤
        (66.5 * 0.000334) ^ 4 ∧
      (∀ x, x ∉ innerSet → g' l x 0 ^ 2 + g' l x 1 ^ 2 ≤ 0.00920 ^ 2) ∧
      let A := trialPencil TA (fun s => realW (g s) s) l
      let t := selected A.scalar
      let U := A.U t
      let Z := A.Z (star t)
      let W₁ := transOpOf (innerSet.indicator (g' l))
      let W₂ := transOpOf (innerSetᶜ.indicator (g' l))
      (‖inner ℂ Z (W₁ U)‖ ≤ chainSw 2 * 0.000334 ∧ ‖inner ℂ Z (W₂ U)‖ ≤ chainSw 8 * 0.00920) ∧
      (∀ x, ‖inner ℂ Z (W₁ x)‖ ≤ chainSw 1 * ‖x‖ / 0.186 * 0.000334 ∧
        ‖inner ℂ Z (W₂ x)‖ ≤ chainSw 7 * ‖x‖ / 0.186 * 0.00920) ∧
      (∀ y, ‖inner ℂ y (W₁ U)‖ ≤ chainSw 0 * ‖y‖ * 0.000334 ∧
        ‖inner ℂ y (W₂ U)‖ ≤ chainSw 6 * ‖y‖ * 0.00920)) :
    ∀ l ∈ J,
      ContDiffAt ℝ 1 (fun s => realW (g s) s) l ∧
      (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (fun z => frozenWae (g l) l z) z) ∧
      let A := trialPencil TA (fun s => realW (g s) s) l
      let t := selected A.scalar
      let Wm := movement (trialPencil TA (fun s => realW (g s) s))
        (trialFrozen TA (fun l z => frozenWae (g l) l z)) l
      binder_type% data in (move_pair (G := ℂ) (H := ℂ)
        Wm (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920) := by
  refine variation_concrete TA g fun l hl => ?_
  obtain ⟨g', u, hgm, hg'm, hgB, hg'B, hu, hderiv, hcont, hinI, hin, hout, hUZ, hZ, hU⟩ := h l hl
  have hl1 : 1 < l := by have := hl.1; norm_num at this ⊢; linarith
  exact ⟨g', u, hgm, hg'm, hgB, hg'B, hu, hderiv, hcont,
    fun z hz => frozenWae_contDiffAt (g l) hl1 hz, hinI, hin, hout, hUZ, hZ, hU⟩

#print axioms transOpCAE_smul
#print axioms frozenC_differentiableAt
#print axioms frozenWae_contDiffAt
#print axioms variation_concrete_fields

end Karman.Wake
