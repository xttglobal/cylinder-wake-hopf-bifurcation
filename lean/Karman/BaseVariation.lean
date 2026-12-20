import Karman.BaseComplex
import Karman.TransportC1
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # λ-dependence of the base transport block via the complex continuation

`notes/lean/base-bound-spec.md`, Part 2, and the frozen-block risk of `notes/lean/base-complex-done.md`.

* `cauchy_half`, `holo_taylor`: a function holomorphic and bounded by M on a disc of radius R has, on the disc of
  radius R/4, a derivative that is 8M/R²-Lipschitz and a first-order Taylor remainder ≤ 8M/R² |t − s|². The
  constants depend only on M and R, which is what makes the estimates uniform in x.
* `BaseHolo l R M`: for a.e. x, each z ↦ C(z)(x)_k is holomorphic on the disc |z − l| < R and bounded by M
  there. **This is the one missing analytic input (BLOCKED, see the note).**
* `contDiffAt_baseTransport_of_holo`: `BaseHolo l R M` (0 < R ≤ l) together with a measurable bounded
  representative d of the l-derivative field gives `ContDiffAt ℝ 1 baseTransport l`.
* `transOpAE`, `transOpCAE`, `frozenWae`: the transport operator of an essentially bounded field, and the frozen
  block built with it, so that `BaseHolo` (an a.e. bound) suffices for it to be the genuine operator;
  `frozenWae_centre`.
-/

noncomputable section
namespace Karman.Wake
open Metric MeasureTheory Filter
open scoped Topology

/-! ## Cauchy estimates with explicit radii -/

lemma cauchy_half {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M) {w : ℂ} (hw : w ∈ ball c (R / 2)) :
    ‖deriv f w‖ ≤ M / (R / 2) := by
  have hsub : closedBall w (R / 2) ⊆ ball c R := fun z hz => by
    rw [mem_closedBall] at hz
    rw [mem_ball] at hw ⊢
    calc dist z c ≤ dist z w + dist w c := dist_triangle _ _ _
      _ < R / 2 + R / 2 := add_lt_add_of_le_of_lt hz hw
      _ = R := by ring
  have hd : DiffContOnCl ℂ f (ball w (R / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball w (by positivity : (R / 2) ≠ 0)]
    exact hf.mono hsub
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hd
    fun z hz => hM z (hsub (sphere_subset_closedBall hz))

theorem holo_taylor {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M) {s t : ℂ}
    (hs : s ∈ ball c (R / 4)) (ht : t ∈ ball c (R / 4)) :
    ‖deriv f t - deriv f s‖ ≤ 8 * M / R ^ 2 * ‖t - s‖ ∧
      ‖f t - f s - (t - s) * deriv f s‖ ≤ 8 * M / R ^ 2 * ‖t - s‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_ball_self hR))
  have hf' : DifferentiableOn ℂ (deriv f) (ball c R) := hf.deriv isOpen_ball
  have hM' : ∀ z ∈ ball c (R / 2), ‖deriv f z‖ ≤ M / (R / 2) := fun z hz =>
    cauchy_half hR hf hM hz
  have h4 : R / 4 = R / 2 / 2 := by ring
  have hK : M / (R / 2) / (R / 2 / 2) = 8 * M / R ^ 2 := by field_simp; ring
  have hf'' : ∀ w ∈ ball c (R / 4), ‖deriv (deriv f) w‖ ≤ 8 * M / R ^ 2 := fun w hw => by
    rw [h4] at hw
    rw [← hK]
    exact cauchy_half (by positivity) (hf'.mono (ball_subset_ball (by linarith))) hM' hw
  have hdiff : ∀ w ∈ ball c (R / 4), DifferentiableAt ℂ (deriv f) w := fun w hw =>
    hf'.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hw))
  have hdifff : ∀ w ∈ ball c (R / 4), DifferentiableAt ℂ f w := fun w hw =>
    hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hw))
  have hK0 : 0 ≤ 8 * M / R ^ 2 := by positivity
  refine ⟨(convex_ball c (R / 4)).norm_image_sub_le_of_norm_deriv_le hdiff hf'' hs ht, ?_⟩
  -- g w = f w − w f'(s) on the segment [s, t]
  set g : ℂ → ℂ := fun w => f w - w * deriv f s with hg
  have hseg : segment ℝ s t ⊆ ball c (R / 4) := (convex_ball c (R / 4)).segment_subset hs ht
  have hgd : ∀ w ∈ segment ℝ s t, HasDerivAt g (deriv f w - deriv f s) w := fun w hw => by
    exact (hdifff w (hseg hw)).hasDerivAt.sub (hasDerivAt_mul_const (deriv f s))
  have hgb : ∀ w ∈ segment ℝ s t, ‖deriv g w‖ ≤ 8 * M / R ^ 2 * ‖t - s‖ := fun w hw => by
    rw [(hgd w hw).deriv]
    calc ‖deriv f w - deriv f s‖ ≤ 8 * M / R ^ 2 * ‖w - s‖ :=
          (convex_ball c (R / 4)).norm_image_sub_le_of_norm_deriv_le hdiff hf'' hs (hseg hw)
      _ ≤ 8 * M / R ^ 2 * ‖t - s‖ :=
          mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw) hK0
  have hmv := (convex_segment s t).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hgd w hw).differentiableAt) hgb (left_mem_segment ℝ s t) (right_mem_segment ℝ s t)
  have e : g t - g s = f t - f s - (t - s) * deriv f s := by simp only [hg]; ring
  rw [e] at hmv
  calc _ ≤ 8 * M / R ^ 2 * ‖t - s‖ * ‖t - s‖ := hmv
    _ = 8 * M / R ^ 2 * ‖t - s‖ ^ 2 := by ring


/-! ## The missing analytic input and the C¹ reduction -/

/-- For a.e. x, each component z ↦ C(z)(x)_k is holomorphic on |z − l| < R and bounded by M there.
BLOCKED: not proved (see `notes/lean/base-complex-done.md`). -/
def BaseHolo (l R M : ℝ) : Prop :=
  ∀ᵐ x ∂(volume : Measure Point), ∀ k : Idx,
    DifferentiableOn ℂ (fun z => Base.baseFlowC z x k) (ball (l : ℂ) R) ∧
      ∀ z ∈ ball (l : ℂ) R, ‖Base.baseFlowC z x k‖ ≤ M

lemma ofReal_mem_ball {l s r : ℝ} (h : s ∈ ball l r) : (s : ℂ) ∈ ball (l : ℂ) r := by
  rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [mem_ball, Real.dist_eq] at h
  exact h

lemma baseFlow_eq_re {s : ℝ} (hs : 0 ≤ s) (x : Point) (k : Idx) :
    baseFlow s x k = (Base.baseFlowC (s : ℂ) x k).re := by
  rw [congrFun (congrFun (baseFlowC_ofReal hs) x) k, Complex.ofReal_re]

/-- **C¹ of the base transport block from the complex continuation.** If C(z)(x) is holomorphic and bounded
on the disc |z − l| < R for a.e. x (`BaseHolo`), and d is a measurable bounded field equal a.e. to
∂_s C(s) = Re (d/dz C)(s) for real s near l, then s ↦ `baseTransport s` is C¹ at l (operator norm). -/
theorem contDiffAt_baseTransport_of_holo {l R M : ℝ} (hR : 0 < R) (hRl : R ≤ l) (hH : BaseHolo l R M)
    (d : ℝ → Point → Idx → ℝ) (hdm : ∀ s, Measurable (d s)) (Bd : ℝ) (hdB : ∀ s x k, |d s x k| ≤ Bd)
    (hd : ∀ s ∈ ball l (R / 4), ∀ᵐ x ∂(volume : Measure Point), ∀ k,
      d s x k = (deriv (fun z => Base.baseFlowC z x k) (s : ℂ)).re) :
    ContDiffAt ℝ 1 baseTransport l := by
  set u : Set ℝ := ball l (R / 4) with hu_def
  have hu : u ∈ 𝓝 l := ball_mem_nhds l (by positivity)
  have hpos : ∀ s ∈ u, 0 ≤ s := fun s hs => by
    rw [hu_def, mem_ball, Real.dist_eq] at hs
    linarith [(abs_lt.1 hs).1]
  set K : ℝ := 8 * M / R ^ 2 with hK
  -- the pointwise estimates, for a.e. x and all real s, s' near l
  have hpt : ∀ᵐ x ∂(volume : Measure Point), ∀ k, ∀ s ∈ u, ∀ s' ∈ u,
      |(deriv (fun z => Base.baseFlowC z x k) (s' : ℂ)).re -
          (deriv (fun z => Base.baseFlowC z x k) (s : ℂ)).re| ≤ K * |s' - s| ∧
      |(Base.baseFlowC (s' : ℂ) x k).re - (Base.baseFlowC (s : ℂ) x k).re -
          (s' - s) * (deriv (fun z => Base.baseFlowC z x k) (s : ℂ)).re| ≤ K * |s' - s| ^ 2 := by
    filter_upwards [hH] with x hx k s hs s' hs'
    obtain ⟨h1, h2⟩ := holo_taylor hR (hx k).1 (hx k).2 (ofReal_mem_ball hs) (ofReal_mem_ball hs')
    have hn : ‖(s' : ℂ) - (s : ℂ)‖ = |s' - s| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hn] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans h1
    · have e : (Base.baseFlowC (s' : ℂ) x k).re - (Base.baseFlowC (s : ℂ) x k).re -
          (s' - s) * (deriv (fun z => Base.baseFlowC z x k) (s : ℂ)).re =
          (Base.baseFlowC (s' : ℂ) x k - Base.baseFlowC (s : ℂ) x k -
            ((s' : ℂ) - (s : ℂ)) * deriv (fun z => Base.baseFlowC z x k) (s : ℂ)).re := by
        rw [Complex.sub_re, Complex.sub_re, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
      rw [e]
      exact (Complex.abs_re_le_norm _).trans h2
  have hK0 : 0 ≤ K := by
    have hM0 : 0 ≤ M := by
      obtain ⟨x, hx⟩ := hH.exists
      exact (norm_nonneg _).trans ((hx 0).2 _ (mem_ball_self hR))
    positivity
  -- near s inside u, with |s' − s| < δ
  have hnear : ∀ s ∈ u, ∀ δ > 0, ∀ᶠ s' in 𝓝 s, s' ∈ u ∧ |s' - s| < δ := fun s hs δ hδ => by
    filter_upwards [isOpen_ball.mem_nhds hs, ball_mem_nhds s hδ] with s' h1 h2
    exact ⟨h1, by rw [mem_ball, Real.dist_eq] at h2; exact h2⟩
  have hderiv : ∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k,
      |transportField s' x k - transportField s x k - (s' - s) * d s x k| ≤ ε * |s' - s| := by
    intro s hs ε hε
    filter_upwards [hnear s hs (ε / (K + 1)) (by positivity)] with s' ⟨hs', hδ⟩
    refine ae_restrict_of_ae ?_
    filter_upwards [hpt, hd s hs, baseField_ae_eq s, baseField_ae_eq s'] with x hx hdx hfs hfs' k
    have e : transportField s' x k - transportField s x k - (s' - s) * d s x k =
        (Base.baseFlowC (s' : ℂ) x k).re - (Base.baseFlowC (s : ℂ) x k).re -
          (s' - s) * (deriv (fun z => Base.baseFlowC z x k) (s : ℂ)).re := by
      simp only [transportField, hfs, hfs', hdx k, baseFlow_eq_re (hpos s hs),
        baseFlow_eq_re (hpos s' hs')]
      ring
    rw [e]
    refine ((hx k s hs s' hs').2).trans ?_
    have ha : 0 ≤ |s' - s| := abs_nonneg _
    have hb : (K + 1) * |s' - s| ≤ ε := by
      have := mul_lt_mul_of_pos_left hδ (by positivity : (0 : ℝ) < K + 1)
      rw [mul_div_cancel₀ _ (by positivity : (K + 1) ≠ 0)] at this
      exact this.le
    calc K * |s' - s| ^ 2 = (K * |s' - s|) * |s' - s| := by ring
      _ ≤ ((K + 1) * |s' - s|) * |s' - s| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ha) ha
      _ ≤ ε * |s' - s| := mul_le_mul_of_nonneg_right hb ha
  have hcont : ∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k, |d s' x k - d s x k| ≤ ε := by
    intro s hs ε hε
    filter_upwards [hnear s hs (ε / (K + 1)) (by positivity)] with s' ⟨hs', hδ⟩
    refine ae_restrict_of_ae ?_
    filter_upwards [hpt, hd s hs, hd s' hs'] with x hx hdx hdx' k
    rw [hdx k, hdx' k]
    refine ((hx k s hs s' hs').1).trans ?_
    have := mul_lt_mul_of_pos_left hδ (by positivity : (0 : ℝ) < K + 1)
    rw [mul_div_cancel₀ _ (by positivity : (K + 1) ≠ 0)] at this
    nlinarith [abs_nonneg (s' - s)]
  have h := VK.contDiffAt_transOp (rotKappa 1) transportField d measurable_transportField hdm
    (fun s => 1 + baseBound s) (fun _ => Bd) transportField_le hdB hu hderiv hcont
  have e : baseTransport = fun s => VK.transOp (rotKappa 1) (transportField s)
      (measurable_transportField s) (1 + baseBound s) (transportField_le s) := rfl
  rw [e]
  exact h


/-! ## The transport operator of an essentially bounded field, and the frozen block with it -/

lemma measurableSet_bounded {b : Point → Idx → ℝ} (hb : Measurable b) (c : ℝ) :
    MeasurableSet {x | ∀ k, |b x k| ≤ c} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le ((measurable_pi_apply k).comp hb).abs measurable_const

open Classical in
/-- 𝒯 of a measurable, essentially bounded field (through its truncation at an a.e. bound), else 0. -/
def transOpAE (b : Point → Idx → ℝ) : VK.E₁ →L[ℂ] VK.E₁ :=
  if h : Measurable b ∧ ∃ B : ℝ, ∀ᵐ x ∂dx, ∀ k, |b x k| ≤ B then
    transOpOf ({x | ∀ k, |b x k| ≤ h.2.choose}.indicator b)
  else 0

/-- `transOpAE b` is `transOp` of any bounded measurable field equal to b a.e. -/
theorem transOpAE_eq {b : Point → Idx → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ᵐ x ∂dx, ∀ k, |b x k| ≤ B)
    {b₀ : Point → Idx → ℝ} (hb₀ : Measurable b₀) {B₀ : ℝ} (hB₀ : ∀ x k, |b₀ x k| ≤ B₀)
    (h : b₀ =ᵐ[dx] b) : transOpAE b = VK.transOp (rotKappa 1) b₀ hb₀ B₀ hB₀ := by
  have hc : Measurable b ∧ ∃ B : ℝ, ∀ᵐ x ∂dx, ∀ k, |b x k| ≤ B := ⟨hb, B, hB⟩
  rw [transOpAE, dif_pos hc]
  set c := hc.2.choose
  have hcB : ∀ᵐ x ∂dx, ∀ k, |b x k| ≤ c := hc.2.choose_spec
  set S := {x | ∀ k, |b x k| ≤ c}
  have hm : Measurable (S.indicator b) := hb.indicator (measurableSet_bounded hb c)
  have hbd : ∀ x k, |S.indicator b x k| ≤ max c 0 := fun x k => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact (hx k).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx]; simp
  rw [transOpOf_eq hm hbd]
  refine VK.transOp_congr_ae _ _ _ _ _ ?_
  filter_upwards [hcB, h] with x hx hx0
  rw [Set.indicator_of_mem (show x ∈ S from hx), hx0]

theorem transOpAE_eq_transOpOf {b : Point → Idx → ℝ} (hb : Measurable b) {B : ℝ}
    (hB : ∀ x k, |b x k| ≤ B) : transOpAE b = transOpOf b := by
  rw [transOpAE_eq hb (Filter.Eventually.of_forall (hB ·)) hb hB (Filter.EventuallyEq.refl _ _),
    transOpOf_eq hb hB]

theorem transOpAE_zero : transOpAE 0 = 0 := by
  have hB : ∀ x k, |(0 : Point → Idx → ℝ) x k| ≤ 0 := fun x k => by simp
  rw [transOpAE_eq_transOpOf (b := (0 : Point → Idx → ℝ)) measurable_const hB, transOpOf_zero]

/-- 𝒯_ℂ for essentially bounded fields. -/
def transOpCAE (b : Point → Idx → ℂ) : VK.E₁ →L[ℂ] VK.E₁ :=
  transOpAE (fun x k => (b x k).re) + Complex.I • transOpAE (fun x k => (b x k).im)

theorem transOpCAE_zero : transOpCAE 0 = 0 := by
  have h1 : (fun x k => ((0 : Point → Idx → ℂ) x k).re) = (0 : Point → Idx → ℝ) := by
    funext x k; simp
  have h2 : (fun x k => ((0 : Point → Idx → ℂ) x k).im) = (0 : Point → Idx → ℝ) := by
    funext x k; simp
  rw [transOpCAE, h1, h2, transOpAE_zero, smul_zero, add_zero]

/-- The frozen block with the essentially bounded transport: W_f(l, z) = W(l) + λ_c 𝒯_ℂ(C(z) − C(l)). -/
def frozenWae (g : Point → Idx → ℝ) (l : ℝ) (z : ℂ) : VK.E₁ →L[ℂ] VK.E₁ :=
  realW g l + transOpCAE (fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k)

theorem frozenWae_centre (g : Point → Idx → ℝ) (l : ℝ) : frozenWae g l (l : ℂ) = realW g l := by
  have h : (fun x k => Base.baseFlowC (l : ℂ) x k - Base.baseFlowC (l : ℂ) x k) =
      (0 : Point → Idx → ℂ) := by
    funext x k; simp
  rw [frozenWae, h, transOpCAE_zero, add_zero]

theorem measurable_baseFlowC (z : ℂ) : Measurable (Base.baseFlowC z) := by
  refine measurable_pi_lambda _ fun k => ?_
  fin_cases k
  · exact (measurable_fderiv_apply_const ℝ (baseStreamC z) ((0 : ℝ), (1 : ℝ))).sub_const 1
  · exact (measurable_fderiv_apply_const ℝ (baseStreamC z) ((1 : ℝ), (0 : ℝ))).neg

/-- Under `BaseHolo l R M`, for every z with |z − l| < R the real and imaginary parts of C(z) − C(l) are
measurable and bounded by 2M a.e., so `transOpAE` takes its first branch on them: the frozen block is the
genuine transport operator of the difference. -/
theorem frozen_difference_ess_bounded {l R M : ℝ} (hR : 0 < R) (hH : BaseHolo l R M) {z : ℂ}
    (hz : z ∈ ball (l : ℂ) R) :
    (Measurable (fun x k => (Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k).re) ∧
      ∀ᵐ x ∂dx, ∀ k, |(Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k).re| ≤ 2 * M) ∧
    (Measurable (fun x k => (Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k).im) ∧
      ∀ᵐ x ∂dx, ∀ k, |(Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k).im| ≤ 2 * M) := by
  have hm : ∀ k, Measurable (fun x => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k) := fun k =>
    ((measurable_pi_apply k).comp (measurable_baseFlowC z)).sub
      ((measurable_pi_apply k).comp (measurable_baseFlowC (l : ℂ)))
  have hn : ∀ᵐ x ∂dx, ∀ k, ‖Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k‖ ≤ 2 * M := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hH] with x hx k
    refine (norm_sub_le _ _).trans ?_
    have := add_le_add ((hx k).2 z hz) ((hx k).2 (l : ℂ) (mem_ball_self hR))
    linarith
  refine ⟨⟨measurable_pi_lambda _ fun k => Complex.measurable_re.comp (hm k), ?_⟩,
    ⟨measurable_pi_lambda _ fun k => Complex.measurable_im.comp (hm k), ?_⟩⟩
  · filter_upwards [hn] with x hx k
    exact (Complex.abs_re_le_norm _).trans (hx k)
  · filter_upwards [hn] with x hx k
    exact (Complex.abs_im_le_norm _).trans (hx k)


/-! ## A measurable representative of the derivative field -/

lemma aemeasurable_derivField {l R M : ℝ} (hH : BaseHolo l R M) {s : ℝ} (hs : (s : ℂ) ∈ ball (l : ℂ) R) :
    AEMeasurable (fun x (k : Idx) => (deriv (fun z => Base.baseFlowC z x k) (s : ℂ)).re) volume := by
  set q : ℕ → Point → Idx → ℝ := fun n x k =>
    (((n : ℂ) + 1) * (Base.baseFlowC ((s : ℂ) + ((n : ℂ) + 1)⁻¹) x k - Base.baseFlowC (s : ℂ) x k)).re
    with hq_def
  have hq : ∀ n, AEMeasurable (q n) volume := fun n =>
    (measurable_pi_lambda _ fun k => Complex.measurable_re.comp
      (measurable_const.mul (((measurable_pi_apply k).comp (measurable_baseFlowC _)).sub
        ((measurable_pi_apply k).comp (measurable_baseFlowC _))))).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae' hq ?_
  have h0 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Complex.ofReal_zero] at this
    refine this.congr fun n => ?_
    simp
  have hseq : Tendsto (fun n : ℕ => (s : ℂ) + ((n : ℂ) + 1)⁻¹) atTop (𝓝[≠] (s : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_const_nhds (x := (s : ℂ))).add h0
    · have hn : ((n : ℂ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
      simpa using hn
  filter_upwards [hH] with x hx
  refine tendsto_pi_nhds.2 fun k => ?_
  have hda : HasDerivAt (fun z => Base.baseFlowC z x k)
      (deriv (fun z => Base.baseFlowC z x k) (s : ℂ)) (s : ℂ) :=
    ((hx k).1.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
  have h2 := (Complex.continuous_re.tendsto _).comp ((hasDerivAt_iff_tendsto_slope.1 hda).comp hseq)
  refine h2.congr fun n => ?_
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, inv_inv, smul_eq_mul, hq_def]

/-- **C¹ of the base transport block from `BaseHolo` alone.** The derivative field is the truncation, at the
Cauchy bound 2M/R, of a measurable representative of Re ∂_z C(s). -/
theorem contDiffAt_baseTransport {l R M : ℝ} (hR : 0 < R) (hRl : R ≤ l) (hH : BaseHolo l R M) :
    ContDiffAt ℝ 1 baseTransport l := by
  classical
  set c : ℝ := M / (R / 2) with hc
  have hsub : ∀ s ∈ ball l (R / 4), (s : ℂ) ∈ ball (l : ℂ) R := fun s hs =>
    ball_subset_ball (by linarith) (ofReal_mem_ball hs)
  have hsub2 : ∀ s ∈ ball l (R / 4), (s : ℂ) ∈ ball (l : ℂ) (R / 2) := fun s hs =>
    ball_subset_ball (by linarith) (ofReal_mem_ball hs)
  let D : ℝ → Point → Idx → ℝ := fun s =>
    if hs : s ∈ ball l (R / 4) then (aemeasurable_derivField hH (hsub s hs)).mk _ else 0
  have hDm : ∀ s, Measurable (D s) := fun s => by
    by_cases hs : s ∈ ball l (R / 4)
    · simp only [D, dif_pos hs]; exact (aemeasurable_derivField hH (hsub s hs)).measurable_mk
    · simp only [D, dif_neg hs]; exact measurable_const
  let d : ℝ → Point → Idx → ℝ := fun s => {x | ∀ k, |D s x k| ≤ c}.indicator (D s)
  have hdm : ∀ s, Measurable (d s) := fun s => (hDm s).indicator (measurableSet_bounded (hDm s) c)
  have hdB : ∀ s x k, |d s x k| ≤ max c 0 := fun s x k => by
    by_cases hx : x ∈ {x | ∀ k, |D s x k| ≤ c}
    · simp only [d, Set.indicator_of_mem hx]; exact (hx k).trans (le_max_left _ _)
    · simp only [d, Set.indicator_of_notMem hx]; simp
  refine contDiffAt_baseTransport_of_holo hR hRl hH d hdm (max c 0) hdB fun s hs => ?_
  have hmk := (aemeasurable_derivField hH (hsub s hs)).ae_eq_mk
  filter_upwards [hmk, hH] with x hx hxH k
  have hDs : D s x = fun k => (deriv (fun z => Base.baseFlowC z x k) (s : ℂ)).re := by
    simp only [D, dif_pos hs]; exact hx.symm
  have hbd : ∀ k, |D s x k| ≤ c := fun k => by
    rw [hDs]
    exact (Complex.abs_re_le_norm _).trans
      (cauchy_half hR (hxH k).1 (hxH k).2 (hsub2 s hs))
  simp only [d, Set.indicator_of_mem (show x ∈ {x | ∀ k, |D s x k| ≤ c} from hbd), hDs]

end Karman.Wake

#print axioms Karman.Wake.holo_taylor
#print axioms Karman.Wake.contDiffAt_baseTransport_of_holo
#print axioms Karman.Wake.transOpAE_eq
#print axioms Karman.Wake.transOpAE_eq_transOpOf
#print axioms Karman.Wake.frozenWae_centre
#print axioms Karman.Wake.measurable_baseFlowC
#print axioms Karman.Wake.frozen_difference_ess_bounded
#print axioms Karman.Wake.contDiffAt_baseTransport
