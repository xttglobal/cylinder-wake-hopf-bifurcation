import Karman.BaseHoloExt
import Karman.BaseTame2

/-! # The λ-derivative stress fields f₇, f₈, f₁₀, f₁₁ are `Loc` (Round 9)

`notes/lean/base-complex-done.md`, Round 9. For m ∈ {7, 8, 10, 11}, `progField m = H0 · ∂_λ f_{m−5}` at λ = LC with
f₂ = e^{−2ξ}Ψ_ξ, f₃ = e^{−2ξ}Ψ_θ, f₅ = e^{−ξ}Ψ_ξ, f₆ = e^{−ξ}Ψ_θ.

From `tameH_matched` on the disc |z − LC| < LC/2: off z-free seam lines of the strip, for every real l in the disc
Ψ_ξ(l) = e^ξ sin θ + Re D_q p_l(q)(1,0) and Ψ_θ(l) = e^ξ cos θ + Re D_q p_l(q)(0,1) (`baseFieldAt_rep`), with
z ↦ D_q p_z(q)v holomorphic and bounded by C e^ξ. Hence ∂_λ at LC is Re of the z-derivative (`deriv_baseFieldAt`),
bounded by C e^ξ/(LC/4) (`cauchy_half`), and the factor e^{−ξ} or e^{−2ξ} makes it bounded on the whole strip.
Measurability: the z-derivative is the a.e. limit of difference quotients of p ↦ D_q p_z(p)v, which are measurable
(`measurable_fderiv_apply_const`).

f₉ = H0·∂_λ(e^{−2ξ}ΔΨ) (second order in q) is not done here: `baseLocOpen_of_nine` takes it as the hypothesis.
-/

noncomputable section
namespace Karman.Wake.Stress
open MeasureTheory Set Filter Real Karman.Wake.BaseBound Metric
open scoped Topology

lemma lc_pos : (0 : ℝ) < LC := by norm_num [LC]

/-- D_q p_z(q) v for the complex matched stream p_z = `matchedC z`. -/
def dirC (v : ℝ × ℝ) (z : ℂ) (q : ℝ × ℝ) : ℂ :=
  fderiv ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC z q.1 q.2) q v

lemma matchedC_fun_ofReal {l : ℝ} (hl : 0 ≤ l) :
    (fun q : ℝ × ℝ => Karman.BaseC.matchedC (l : ℂ) q.1 q.2) = fun q => ((pm l q : ℝ) : ℂ) :=
  funext fun q => Karman.BaseC.matchedC_ofReal hl q.1 q.2

lemma dirC_ofReal {l : ℝ} (hl : 0 ≤ l) (v q : ℝ × ℝ) :
    dirC v (l : ℂ) q = ((fderiv ℝ (pm l) q v : ℝ) : ℂ) := by
  unfold dirC
  rw [matchedC_fun_ofReal hl]
  exact Karman.Wake.fderiv_ofReal_comp (pm l) q v

lemma pm_differentiableAt {l : ℝ} (hl : 0 ≤ l) {q : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC (l : ℂ) q.1 q.2) q) :
    DifferentiableAt ℝ (pm l) q := by
  rw [matchedC_fun_ofReal hl] at hd
  have := Complex.reCLM.differentiableAt.comp q hd
  simpa [Function.comp_def] using this

/-- Direction, weight and explicit part of f_k, k ∈ {2, 3, 5, 6}. -/
def vk (k : ℕ) : ℝ × ℝ := if k = 2 ∨ k = 5 then ((1 : ℝ), (0 : ℝ)) else ((0 : ℝ), (1 : ℝ))
def Bk (k : ℕ) (ξ : ℝ) : ℝ := if k ≤ 3 then exp (-2 * ξ) else exp (-ξ)
def Ak (k : ℕ) (ξ θ : ℝ) : ℝ := if k = 2 ∨ k = 5 then exp ξ * sin θ else exp ξ * cos θ

lemma norm_vk (k : ℕ) : ‖vk k‖ = 1 := by
  unfold vk; split_ifs <;> simp

lemma Bk_pos (k : ℕ) (ξ : ℝ) : 0 < Bk k ξ := by
  unfold Bk; split_ifs <;> positivity

lemma Bk_le (k : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) : Bk k ξ ≤ exp (-ξ) := by
  unfold Bk; split_ifs
  · exact exp_le_exp.2 (by linarith)
  · exact le_rfl

lemma continuous_Bk (k : ℕ) : Continuous (fun p : ℝ × ℝ => Bk k p.1) := by
  unfold Bk; split_ifs <;> fun_prop

/-- Off the seams, at a real l with p_l differentiable at q: f_k(l) = B_k (A_k + Re D_q p_l(q) v_k). -/
lemma baseFieldAt_rep {k : ℕ} (hk : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6) {l : ℝ} (hl : 0 ≤ l) {q : ℝ × ℝ}
    (hq : q ∈ strip)
    (hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC (l : ℂ) q.1 q.2) q) :
    baseFieldAt l k q.1 q.2 = Bk k q.1 * (Ak k q.1 q.2 + (dirC (vk k) (l : ℂ) q).re) := by
  have hp := pm_differentiableAt hl hd
  have hx : baseXi l q.1 q.2 = exp q.1 * sin q.2 + (dirC ((1 : ℝ), (0 : ℝ)) (l : ℂ) q).re := by
    rw [baseXi_eq l hq hp, dirC_ofReal hl, Complex.ofReal_re]
  have ht : baseTh l q.1 q.2 = exp q.1 * cos q.2 + (dirC ((0 : ℝ), (1 : ℝ)) (l : ℂ) q).re := by
    rw [baseTh_eq l hq hp, dirC_ofReal hl, Complex.ofReal_re]
  rcases hk with rfl | rfl | rfl | rfl <;> simp [baseFieldAt, Bk, Ak, vk, hx, ht]

lemma hasDerivAt_re_ofReal {f : ℂ → ℂ} {c s : ℝ} (hs : 0 < s) (hf : DifferentiableOn ℂ f (ball (c : ℂ) s)) :
    HasDerivAt (fun l : ℝ => (f l).re) (deriv f c).re c :=
  ((hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hs))).hasDerivAt).real_of_complex

/-- ∂_λ f_k at LC is B_k · Re ∂_z D_q p_z(q) v_k at z = LC. -/
lemma deriv_baseFieldAt {k : ℕ} (hk : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hD : ∀ z ∈ ball (LC : ℂ) (LC / 2),
      DifferentiableAt ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC z q.1 q.2) q)
    (hG : DifferentiableOn ℂ (fun z => dirC (vk k) z q) (ball (LC : ℂ) (LC / 2))) :
    deriv (fun l => baseFieldAt l k q.1 q.2) LC =
      Bk k q.1 * (deriv (fun z => dirC (vk k) z q) (LC : ℂ)).re := by
  have hs : (0 : ℝ) < LC / 2 := half_pos lc_pos
  have hev : (fun l => baseFieldAt l k q.1 q.2) =ᶠ[𝓝 LC]
      fun l => Bk k q.1 * (Ak k q.1 q.2 + (dirC (vk k) (l : ℂ) q).re) := by
    filter_upwards [(isOpen_ball (x := LC) (ε := LC / 2)).mem_nhds (mem_ball_self hs)] with l hl
    have hl0 : 0 ≤ l := by
      rw [mem_ball, Real.dist_eq] at hl
      linarith [(abs_lt.1 hl).1, lc_pos]
    exact baseFieldAt_rep hk hl0 hq (hD _ (Karman.Wake.ofReal_mem_ball hl))
  have hd := ((hasDerivAt_re_ofReal hs hG).const_add (Ak k q.1 q.2)).const_mul (Bk k q.1)
  rw [hev.deriv_eq, hd.deriv]

lemma progField_lam {m : ℕ} (hm : 7 ≤ m) (ξ θ : ℝ) :
    progField m ξ θ = ((H0 * deriv (fun l => baseFieldAt l (m - 5) ξ θ) LC : ℝ) : ℂ) := by
  unfold progField
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **f₇, f₈, f₁₀, f₁₁ are `Loc`**, with no hypothesis (bounded on the whole half strip). -/
theorem loc_lam {m : ℕ} (hm : m = 7 ∨ m = 8 ∨ m = 10 ∨ m = 11) : Loc (progField m) := by
  have hR : (0 : ℝ) < LC / 2 := half_pos lc_pos
  obtain ⟨Kξ, Kθ, C, hC, h⟩ := Karman.BaseC.tameH_matched hR (half_lt_self lc_pos)
  have hk : m - 5 = 2 ∨ m - 5 = 3 ∨ m - 5 = 5 ∨ m - 5 = 6 := by omega
  have hm7 : 7 ≤ m := by omega
  have hae : ∀ᵐ p ∂(volume.restrict stripS), p ∈ strip ∧ p.1 ∉ Kξ ∧ p.2 ∉ Kθ := by
    rw [restrict_stripS]
    filter_upwards [ae_restrict_mem isOpen_strip.measurableSet,
      ae_restrict_of_ae (ae_off_seams Kξ Kθ)] with p h1 h2
    exact ⟨h1, h2⟩
  set D : ℝ × ℝ → ℂ := fun p => deriv (fun z => dirC (vk (m - 5)) z p) (LC : ℂ) with hDdef
  set G : ℝ × ℝ → ℂ := fun p => ((H0 * (Bk (m - 5) p.1 * (D p).re) : ℝ) : ℂ) with hGdef
  have heq : ∀ᵐ p ∂(volume.restrict stripS), progField m p.1 p.2 = G p := by
    filter_upwards [hae] with p ⟨hp, h1, h2⟩
    obtain ⟨-, g, bd⟩ := h p hp h1 h2
    rw [progField_lam hm7, deriv_baseFieldAt hk hp (fun z hz => (bd z hz).1) (g (vk (m - 5)))]
  -- the bound
  have hbd : ∀ᵐ p ∂(volume.restrict stripS), ‖G p‖ ≤ |H0| * (C / (LC / 2 / 2)) := by
    filter_upwards [hae] with p ⟨hp, h1, h2⟩
    obtain ⟨-, g, bd⟩ := h p hp h1 h2
    have hM : ∀ z ∈ ball (LC : ℂ) (LC / 2), ‖dirC (vk (m - 5)) z p‖ ≤ C * exp p.1 := fun z hz => by
      have hb := (bd z hz).2.2
      rw [one_mul] at hb
      refine ((fderiv ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC z q.1 q.2) p).le_opNorm _).trans ?_
      rw [norm_vk, mul_one]
      exact hb
    have hc : ‖D p‖ ≤ C * exp p.1 / (LC / 2 / 2) :=
      Karman.Wake.cauchy_half hR (g (vk (m - 5))) hM (mem_ball_self (half_pos hR))
    have hre : |(D p).re| ≤ C * exp p.1 / (LC / 2 / 2) := (Complex.abs_re_le_norm _).trans hc
    have hB := Bk_le (m - 5) hp.1.le
    have hB0 := Bk_pos (m - 5) p.1
    have hX : (0 : ℝ) < LC / 2 / 2 := half_pos hR
    have he : exp (-p.1) * (C * exp p.1 / (LC / 2 / 2)) = C / (LC / 2 / 2) := by
      rw [Real.exp_neg]; field_simp
    rw [hGdef]
    simp only
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hB0]
    calc |H0| * (Bk (m - 5) p.1 * |(D p).re|)
        ≤ |H0| * (exp (-p.1) * (C * exp p.1 / (LC / 2 / 2))) := by
          gcongr
      _ = |H0| * (C / (LC / 2 / 2)) := by rw [he]
  -- measurability
  have hDm : AEStronglyMeasurable D (volume.restrict stripS) := by
    set qn : ℕ → ℝ × ℝ → ℂ := fun n p => ((n : ℂ) + 1) *
      (dirC (vk (m - 5)) ((LC : ℂ) + ((n : ℂ) + 1)⁻¹) p - dirC (vk (m - 5)) (LC : ℂ) p) with hqn_def
    have hqn : ∀ n, AEStronglyMeasurable (qn n) (volume.restrict stripS) := fun n =>
      (measurable_const.mul ((measurable_fderiv_apply_const ℝ _ _).sub
        (measurable_fderiv_apply_const ℝ _ _))).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hqn ?_
    have h0 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Complex.ofReal_zero] at this
      refine this.congr fun n => ?_
      simp
    have hseq : Tendsto (fun n : ℕ => (LC : ℂ) + ((n : ℂ) + 1)⁻¹) atTop (𝓝[≠] (LC : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa using (tendsto_const_nhds (x := (LC : ℂ))).add h0
      · have hn : ((n : ℂ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
        simpa using hn
    filter_upwards [hae] with p ⟨hp, h1, h2⟩
    obtain ⟨-, g, -⟩ := h p hp h1 h2
    have hda : HasDerivAt (fun z => dirC (vk (m - 5)) z p) (D p) (LC : ℂ) :=
      ((g (vk (m - 5))).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
    refine ((hasDerivAt_iff_tendsto_slope.1 hda).comp hseq).congr fun n => ?_
    simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, inv_inv, smul_eq_mul, hqn_def]
  have hGm : AEStronglyMeasurable G (volume.restrict stripS) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul
      ((continuous_Bk (m - 5)).measurable.aestronglyMeasurable.mul
        (Complex.continuous_re.comp_aestronglyMeasurable hDm)))
  refine ⟨hGm.congr (heq.mono fun p hp => hp.symm), ⟨|H0| * (C / (LC / 2 / 2)), ?_⟩⟩
  filter_upwards [heq, hbd] with p e b
  intro _
  rw [e]
  exact b

/-! ## f₉: reduction to the second-order holomorphy of the matched stream -/

lemma baseXi_dir {l : ℝ} (hl : 0 ≤ l) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC (l : ℂ) q.1 q.2) q) :
    baseXi l q.1 q.2 = exp q.1 * sin q.2 + (dirC ((1 : ℝ), (0 : ℝ)) (l : ℂ) q).re := by
  rw [baseXi_eq l hq (pm_differentiableAt hl hd), dirC_ofReal hl, Complex.ofReal_re]

lemma baseTh_dir {l : ℝ} (hl : 0 ≤ l) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC (l : ℂ) q.1 q.2) q) :
    baseTh l q.1 q.2 = exp q.1 * cos q.2 + (dirC ((0 : ℝ), (1 : ℝ)) (l : ℂ) q).re := by
  rw [baseTh_eq l hq (pm_differentiableAt hl hd), dirC_ofReal hl, Complex.ofReal_re]

/-- ∂_ξ D_q p_z(q)(1,0) + ∂_θ D_q p_z(q)(0,1), the complex Laplacian of p_z along the coordinate lines. -/
def lap2 (z : ℂ) (q : ℝ × ℝ) : ℂ :=
  deriv (fun s => dirC ((1 : ℝ), (0 : ℝ)) z (s, q.2)) q.1 +
    deriv (fun t => dirC ((0 : ℝ), (1 : ℝ)) z (q.1, t)) q.2

/-- **The open input for f₉ (BLOCKED).** On a disc about LC, off finitely many z-free lines of the strip: the
line derivatives in `lap2` exist, z ↦ `lap2 z q` is holomorphic, and it is bounded for ξ ≤ ξL. -/
def LapHolo : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ K1 K2 : Finset ℝ, ∃ M : ℝ, ∀ q ∈ strip, q.1 ∉ K1 → q.2 ∉ K2 →
    (∀ z ∈ ball (LC : ℂ) R, DifferentiableAt ℝ (fun s => dirC ((1 : ℝ), (0 : ℝ)) z (s, q.2)) q.1 ∧
      DifferentiableAt ℝ (fun t => dirC ((0 : ℝ), (1 : ℝ)) z (q.1, t)) q.2) ∧
    DifferentiableOn ℂ (fun z => lap2 z q) (ball (LC : ℂ) R) ∧
    (q.1 ≤ TrialStream.ξL → ∀ z ∈ ball (LC : ℂ) R, ‖lap2 z q‖ ≤ M)

lemma hasDerivAt_re_real {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s => (f s).re) f'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  exact this

/-- Off the seams of `tameH_matched` and of `LapHolo`, at real l in the disc: ΔΨ(l) = Re lap2 l q. -/
lemma baseLap_rep {Kξ Kθ : Finset ℝ} {l : ℝ} (hl : 0 ≤ l) {q : ℝ × ℝ} (hq : q ∈ strip)
    (h1 : q.1 ∉ Kξ) (h2 : q.2 ∉ Kθ)
    (hD : ∀ p ∈ strip, p.1 ∉ Kξ → p.2 ∉ Kθ →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC (l : ℂ) q.1 q.2) p)
    (hs : DifferentiableAt ℝ (fun s => dirC ((1 : ℝ), (0 : ℝ)) (l : ℂ) (s, q.2)) q.1)
    (ht : DifferentiableAt ℝ (fun t => dirC ((0 : ℝ), (1 : ℝ)) (l : ℂ) (q.1, t)) q.2) :
    baseLap l q.1 q.2 = (lap2 (l : ℂ) q).re := by
  have hK1 : ∀ᶠ s in 𝓝 q.1, s ∉ Kξ := Kξ.finite_toSet.isClosed.isOpen_compl.mem_nhds h1
  have hK2 : ∀ᶠ t in 𝓝 q.2, t ∉ Kθ := Kθ.finite_toSet.isClosed.isOpen_compl.mem_nhds h2
  have hS1 : ∀ᶠ s in 𝓝 q.1, (s, q.2) ∈ strip :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (isOpen_strip.mem_nhds hq)
  have hS2 : ∀ᶠ t in 𝓝 q.2, (q.1, t) ∈ strip :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (isOpen_strip.mem_nhds hq)
  have e1 : (fun s => baseXi l s q.2) =ᶠ[𝓝 q.1]
      fun s => exp s * sin q.2 + (dirC ((1 : ℝ), (0 : ℝ)) (l : ℂ) (s, q.2)).re := by
    filter_upwards [hK1, hS1] with s hs1 hs2
    exact baseXi_dir hl hs2 (hD _ hs2 hs1 h2)
  have e2 : (fun t => baseTh l q.1 t) =ᶠ[𝓝 q.2]
      fun t => exp q.1 * cos t + (dirC ((0 : ℝ), (1 : ℝ)) (l : ℂ) (q.1, t)).re := by
    filter_upwards [hK2, hS2] with t ht1 ht2
    exact baseTh_dir hl ht2 (hD _ ht2 h1 ht1)
  have d1 : HasDerivAt (fun s => exp s * sin q.2 + (dirC ((1 : ℝ), (0 : ℝ)) (l : ℂ) (s, q.2)).re)
      (exp q.1 * sin q.2 + (deriv (fun s => dirC ((1 : ℝ), (0 : ℝ)) (l : ℂ) (s, q.2)) q.1).re) q.1 :=
    ((hasDerivAt_exp q.1).mul_const (sin q.2)).add (hasDerivAt_re_real hs.hasDerivAt)
  have d2 : HasDerivAt (fun t => exp q.1 * cos t + (dirC ((0 : ℝ), (1 : ℝ)) (l : ℂ) (q.1, t)).re)
      (exp q.1 * -sin q.2 + (deriv (fun t => dirC ((0 : ℝ), (1 : ℝ)) (l : ℂ) (q.1, t)) q.2).re) q.2 :=
    ((hasDerivAt_cos q.2).const_mul (exp q.1)).add (hasDerivAt_re_real ht.hasDerivAt)
  unfold baseLap lap2
  rw [e1.deriv_eq, e2.deriv_eq, d1.deriv, d2.deriv, Complex.add_re]
  ring

/-- p ↦ ∂_s g(s, p₂) at p₁ is a.e.-strongly measurable where the line derivative exists a.e. -/
lemma aesm_deriv_fst {g : ℝ × ℝ → ℂ} (hg : Measurable g) {μ : Measure (ℝ × ℝ)}
    (hd : ∀ᵐ p ∂μ, DifferentiableAt ℝ (fun s => g (s, p.2)) p.1) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => deriv (fun s => g (s, p.2)) p.1) μ := by
  set qn : ℕ → ℝ × ℝ → ℂ := fun n p => (((n : ℝ) + 1 : ℝ) : ℂ) *
    (g (p.1 + ((n : ℝ) + 1)⁻¹, p.2) - g p) with hqn
  have hm : ∀ n, AEStronglyMeasurable (qn n) μ := fun n => by
    have h1 : Measurable (fun p : ℝ × ℝ => g (p.1 + ((n : ℝ) + 1)⁻¹, p.2)) :=
      hg.comp ((measurable_fst.add_const _).prodMk measurable_snd)
    exact ((h1.sub hg).const_mul _).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hm ?_
  filter_upwards [hd] with p hp
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hseq : Tendsto (fun n : ℕ => p.1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] p.1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_const_nhds (x := p.1)).add h0
    · have : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      simpa using this
  refine ((hasDerivAt_iff_tendsto_slope.1 hp.hasDerivAt).comp hseq).congr fun n => ?_
  simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, inv_inv, hqn]
  rw [Complex.real_smul]

lemma aesm_deriv_snd {g : ℝ × ℝ → ℂ} (hg : Measurable g) {μ : Measure (ℝ × ℝ)}
    (hd : ∀ᵐ p ∂μ, DifferentiableAt ℝ (fun t => g (p.1, t)) p.2) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => deriv (fun t => g (p.1, t)) p.2) μ := by
  set qn : ℕ → ℝ × ℝ → ℂ := fun n p => (((n : ℝ) + 1 : ℝ) : ℂ) *
    (g (p.1, p.2 + ((n : ℝ) + 1)⁻¹) - g p) with hqn
  have hm : ∀ n, AEStronglyMeasurable (qn n) μ := fun n => by
    have h1 : Measurable (fun p : ℝ × ℝ => g (p.1, p.2 + ((n : ℝ) + 1)⁻¹)) :=
      hg.comp (measurable_fst.prodMk (measurable_snd.add_const _))
    exact ((h1.sub hg).const_mul _).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hm ?_
  filter_upwards [hd] with p hp
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hseq : Tendsto (fun n : ℕ => p.2 + ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] p.2) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_const_nhds (x := p.2)).add h0
    · have : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      simpa using this
  refine ((hasDerivAt_iff_tendsto_slope.1 hp.hasDerivAt).comp hseq).congr fun n => ?_
  simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, inv_inv, hqn]
  rw [Complex.real_smul]

/-- p ↦ ∂_z F(z, p) at c, from measurable F(z, ·) on a disc and a.e. differentiability in z. -/
lemma aesm_deriv_z {F : ℂ → ℝ × ℝ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) {μ : Measure (ℝ × ℝ)}
    (hF : ∀ z ∈ ball c r, AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ p ∂μ, DifferentiableAt ℂ (fun z => F z p) c) :
    AEStronglyMeasurable (fun p => deriv (fun z => F z p) c) μ := by
  set h : ℕ → ℂ := fun n => (((r / 2) / ((n : ℝ) + 1) : ℝ) : ℂ) with hh
  have hpos : ∀ n : ℕ, 0 < (r / 2) / ((n : ℝ) + 1) := fun n => by positivity
  have hne : ∀ n, h n ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hpos n).ne'
  have hin : ∀ n, c + h n ∈ ball c r := fun n => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hh, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hpos n)]
    calc (r / 2) / ((n : ℝ) + 1) ≤ r / 2 := div_le_self (by positivity) (by
          have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
      _ < r := half_lt_self hr
  set qn : ℕ → ℝ × ℝ → ℂ := fun n p => (h n)⁻¹ * (F (c + h n) p - F c p) with hqn
  have hm : ∀ n, AEStronglyMeasurable (qn n) μ := fun n =>
    aestronglyMeasurable_const.mul ((hF _ (hin n)).sub (hF _ (mem_ball_self hr)))
  refine aestronglyMeasurable_of_tendsto_ae atTop hm ?_
  have h0 : Tendsto h atTop (𝓝 0) := by
    have t1 : Tendsto (fun n : ℕ => (r / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r / 2)
      simpa [div_eq_mul_inv, one_div] using this
    have := (Complex.continuous_ofReal.tendsto 0).comp t1
    rw [Complex.ofReal_zero] at this
    exact this
  have hseq : Tendsto (fun n => c + h n) atTop (𝓝[≠] c) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_const_nhds (x := c)).add h0
    · simpa using hne n
  filter_upwards [hd] with p hp
  refine ((hasDerivAt_iff_tendsto_slope.1 hp.hasDerivAt).comp hseq).congr fun n => ?_
  simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, smul_eq_mul, hqn]

lemma progField_nine (ξ θ : ℝ) :
    progField 9 ξ θ = ((H0 * deriv (fun l => exp (-2 * ξ) * baseLap l ξ θ) LC : ℝ) : ℂ) := by
  rw [progField_lam (by norm_num)]
  simp [baseFieldAt]

/-- **f₉ is `Loc` under `LapHolo`.** -/
theorem loc_nine_of_lapHolo (H : LapHolo) : Loc (progField 9) := by
  obtain ⟨R₀, hR₀, K1, K2, M, hL⟩ := H
  have hR2 : (0 : ℝ) < LC / 2 := half_pos lc_pos
  obtain ⟨Kξ, Kθ, C, hC, h⟩ := Karman.BaseC.tameH_matched hR2 (half_lt_self lc_pos)
  set R : ℝ := min R₀ (LC / 2) with hRdef
  have hR : 0 < R := lt_min hR₀ hR2
  have hsub0 : ball (LC : ℂ) R ⊆ ball (LC : ℂ) R₀ := ball_subset_ball (min_le_left _ _)
  have hsub2 : ball (LC : ℂ) R ⊆ ball (LC : ℂ) (LC / 2) := ball_subset_ball (min_le_right _ _)
  have hae : ∀ᵐ p ∂(volume.restrict stripS), p ∈ strip ∧ p.1 ∉ Kξ ∪ K1 ∧ p.2 ∉ Kθ ∪ K2 := by
    rw [restrict_stripS]
    filter_upwards [ae_restrict_mem isOpen_strip.measurableSet,
      ae_restrict_of_ae (ae_off_seams (Kξ ∪ K1) (Kθ ∪ K2))] with p h1 h2
    exact ⟨h1, h2⟩
  set D : ℝ × ℝ → ℂ := fun p => deriv (fun z => lap2 z p) (LC : ℂ) with hDdef
  set G : ℝ × ℝ → ℂ := fun p => ((H0 * (exp (-2 * p.1) * (D p).re) : ℝ) : ℂ) with hGdef
  have heq : ∀ᵐ p ∂(volume.restrict stripS), progField 9 p.1 p.2 = G p := by
    filter_upwards [hae] with p ⟨hp, h1, h2⟩
    simp only [Finset.mem_union, not_or] at h1 h2
    obtain ⟨hdl, hhol, -⟩ := hL p hp h1.2 h2.2
    have hev : (fun l => exp (-2 * p.1) * baseLap l p.1 p.2) =ᶠ[𝓝 LC]
        fun l => exp (-2 * p.1) * (lap2 (l : ℂ) p).re := by
      filter_upwards [(isOpen_ball (x := LC) (ε := R)).mem_nhds (mem_ball_self hR)] with l hl
      have hlc : (l : ℂ) ∈ ball (LC : ℂ) R := Karman.Wake.ofReal_mem_ball hl
      have hl0 : 0 ≤ l := by
        rw [mem_ball, Real.dist_eq] at hl
        have := min_le_right R₀ (LC / 2)
        linarith [(abs_lt.1 hl).1, lc_pos]
      rw [baseLap_rep hl0 hp h1.1 h2.1
        (fun p' hp' a b => ((h p' hp' a b).2.2 _ (hsub2 hlc)).1)
        (hdl _ (hsub0 hlc)).1 (hdl _ (hsub0 hlc)).2]
    have hd := (hasDerivAt_re_ofReal hR (hhol.mono hsub0)).const_mul (exp (-2 * p.1))
    rw [progField_nine, hev.deriv_eq, hd.deriv]
  have hbd : ∀ᵐ p ∂(volume.restrict stripS), p.1 ≤ TrialStream.ξL → ‖G p‖ ≤ |H0| * (M / (R / 2)) := by
    filter_upwards [hae] with p ⟨hp, h1, h2⟩ hξ
    simp only [Finset.mem_union, not_or] at h1 h2
    obtain ⟨-, hhol, hb⟩ := hL p hp h1.2 h2.2
    have hc : ‖D p‖ ≤ M / (R / 2) :=
      Karman.Wake.cauchy_half hR (hhol.mono hsub0) (fun z hz => hb hξ z (hsub0 hz))
        (mem_ball_self (half_pos hR))
    have hre : |(D p).re| ≤ M / (R / 2) := (Complex.abs_re_le_norm _).trans hc
    have he : exp (-2 * p.1) ≤ 1 := exp_le_one_iff.2 (by linarith [hp.1])
    rw [hGdef]
    simp only
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have h0 : 0 ≤ M / (R / 2) := (abs_nonneg _).trans hre
    calc |H0| * (exp (-2 * p.1) * |(D p).re|) ≤ |H0| * (1 * (M / (R / 2))) := by gcongr
      _ = |H0| * (M / (R / 2)) := by rw [one_mul]
  -- measurability
  have hLm : ∀ z ∈ ball (LC : ℂ) R, AEStronglyMeasurable (lap2 z) (volume.restrict stripS) := by
    intro z hz
    have hz0 := hsub0 hz
    have hd1 : ∀ᵐ p ∂(volume.restrict stripS),
        DifferentiableAt ℝ (fun s => dirC ((1 : ℝ), (0 : ℝ)) z (s, p.2)) p.1 := by
      filter_upwards [hae] with p ⟨hp, h1, h2⟩
      simp only [Finset.mem_union, not_or] at h1 h2
      exact ((hL p hp h1.2 h2.2).1 z hz0).1
    have hd2 : ∀ᵐ p ∂(volume.restrict stripS),
        DifferentiableAt ℝ (fun t => dirC ((0 : ℝ), (1 : ℝ)) z (p.1, t)) p.2 := by
      filter_upwards [hae] with p ⟨hp, h1, h2⟩
      simp only [Finset.mem_union, not_or] at h1 h2
      exact ((hL p hp h1.2 h2.2).1 z hz0).2
    exact (aesm_deriv_fst (measurable_fderiv_apply_const ℝ _ _) hd1).add
      (aesm_deriv_snd (measurable_fderiv_apply_const ℝ _ _) hd2)
  have hDm : AEStronglyMeasurable D (volume.restrict stripS) := by
    refine aesm_deriv_z hR hLm ?_
    filter_upwards [hae] with p ⟨hp, h1, h2⟩
    simp only [Finset.mem_union, not_or] at h1 h2
    exact ((hL p hp h1.2 h2.2).2.1.mono hsub0).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hGm : AEStronglyMeasurable G (volume.restrict stripS) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul
      ((by fun_prop : Continuous (fun p : ℝ × ℝ => exp (-2 * p.1))).measurable.aestronglyMeasurable.mul
        (Complex.continuous_re.comp_aestronglyMeasurable hDm)))
  refine ⟨hGm.congr (heq.mono fun p hp => hp.symm), ⟨|H0| * (M / (R / 2)), ?_⟩⟩
  filter_upwards [heq, hbd] with p e b hξ
  rw [e]
  exact b hξ

end Karman.Wake.Stress

namespace Karman.Wake.Base
open Karman.Wake.Stress

/-- `BaseLocOpenLam` from f₉ alone. -/
theorem baseLocOpenLam_of_nine (h9 : Loc (progField 9)) : BaseLocOpenLam := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact loc_lam (by norm_num)
  · exact loc_lam (by norm_num)
  · exact h9
  · exact loc_lam (by norm_num)
  · exact loc_lam (by norm_num)

/-- `BaseLocOpen` from f₉ alone (hence `stress_memLp`, `rT_eq` under that one hypothesis). -/
theorem baseLocOpen_of_nine (h9 : Loc (progField 9)) : BaseLocOpen :=
  baseLocOpen_of_lam (baseLocOpenLam_of_nine h9)

/-- `BaseLocOpen` from the second-order holomorphy input alone. -/
theorem baseLocOpen_of_lapHolo (H : LapHolo) : BaseLocOpen :=
  baseLocOpen_of_nine (loc_nine_of_lapHolo H)

end Karman.Wake.Base


/-! ## Round 11: splitting `LapHolo` into interior and exterior -/

namespace Karman.Wake.Stress
open MeasureTheory Set Filter Real Karman.Wake.BaseBound Metric Karman.Wake.Base
open scoped Topology
open private dyadic splineWords rowField from Karman.BaseData
open private basis radialKnot angularBasis from Karman.BaseFlow

/-- The line Laplacian of a complex function on the strip: ∂_ξ (D F(·)(1,0)) + ∂_θ (D F(·)(0,1)). -/
def lapL (F : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  deriv (fun s => fderiv ℝ F (s, q.2) ((1 : ℝ), (0 : ℝ))) q.1 +
    deriv (fun t => fderiv ℝ F (q.1, t) ((0 : ℝ), (1 : ℝ))) q.2

lemma lap2_eq_lapL (z : ℂ) (q : ℝ × ℝ) :
    lap2 z q = lapL (fun y => Karman.BaseC.matchedC z y.1 y.2) q := rfl

/-- The exterior piece of the matched stream, with its cutoff χ = rise(bx 167, bx 174, ξ). -/
def extC (z : ℂ) (y : ℝ × ℝ) : ℂ :=
  ((rise (bx 167) (bx 174) y.1 : ℝ) : ℂ) * Karman.BaseC.exteriorC z y.1 y.2

/-- **The open exterior input (BLOCKED).** On a disc about LC, off finitely many z-free lines of the strip: the
line derivatives of D extC_z exist, z ↦ lapL (extC z) q is holomorphic, and bounded for ξ ≤ ξL.
Route: a `TameH2` calculus (`TameH` plus holomorphic, bounded line second derivatives, closed under add, mul,
coeff, z-free `Tame2` lifts and the sqrt-sector composition H(√z·y(q)), with
∂²_q H(√z y) = H″(√z y) z y′² + H′(√z y) √z y″), or compactness of closed disc × [bx 167, ξL] × [0, π] (the
support of the cutoff below ξL) together with joint continuity of the line second derivatives in (z, q). -/
def LapHoloExt : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ K1 K2 : Finset ℝ, ∃ M : ℝ, ∀ q ∈ strip, q.1 ∉ K1 → q.2 ∉ K2 →
    (∀ z ∈ ball (LC : ℂ) R,
      DifferentiableAt ℝ (fun s => fderiv ℝ (extC z) (s, q.2) ((1 : ℝ), (0 : ℝ))) q.1 ∧
      DifferentiableAt ℝ (fun t => fderiv ℝ (extC z) (q.1, t) ((0 : ℝ), (1 : ℝ))) q.2) ∧
    DifferentiableOn ℂ (fun z => lapL (extC z) q) (ball (LC : ℂ) R) ∧
    (q.1 ≤ TrialStream.ξL → ∀ z ∈ ball (LC : ℂ) R, ‖lapL (extC z) q‖ ≤ M)

/-- The z-free interior pieces with the cutoff 1 − χ. -/
def fK (k : ℕ) (y : ℝ × ℝ) : ℝ := (1 - rise (bx 167) (bx 174) y.1) * Karman.BaseC.interiorK k y.1 y.2
def fW (y : ℝ × ℝ) : ℝ := (1 - rise (bx 167) (bx 174) y.1) * Karman.BaseC.wallF y.1 y.2

lemma tame2_interiorK (R : ℝ) (k : ℕ) :
    Tame2 R (fun q : ℝ × ℝ => Karman.BaseC.interiorK k q.1 q.2) := by
  have hs : Tame2 R (fun q : ℝ × ℝ => ∑ i ∈ Finset.Ico (2 : ℕ) 186, basis radialKnot q.1 12 i *
      ∑ j ∈ Finset.range (spans i), dyadic splineWords (6 * (rowField i 2 + j) + k) * angularBasis i j q.2) :=
    Tame2.sum _ fun i _ => (Tame2.pw_fst (pw2_of_locC2 (locC2_radial i))).mul
      (Tame2.sum _ fun j _ => (Tame2.pw_snd (pwSnd_of_locC2 (locC2_angular i j))).const_mul _)
  exact hs.congr fun q _ => rfl

lemma tame2_wallF (R : ℝ) : Tame2 R (fun q : ℝ × ℝ => Karman.BaseC.wallF q.1 q.2) := by
  have hsin : Tame2 R (fun q : ℝ × ℝ => sin q.2) :=
    Tame2.pw_snd (pwSnd_of_local (ι := Unit) (fun _ => sin) (fun _ => contDiff_sin) ∅
      fun _ _ _ _ => ⟨(), Filter.EventuallyEq.rfl⟩)
  have hw : Tame2 R (fun q : ℝ × ℝ => (1 + 2 * q.1) * exp (-q.1) * sin q.2) :=
    (Tame2.pw_fst (F := fun x => (1 + 2 * x) * exp (-x))
      (pw2_of_contDiff ((contDiff_const.add (contDiff_const.mul contDiff_id)).mul
        contDiff_neg.exp))).mul hsin
  exact hw.congr fun q _ => rfl

lemma tame2_fK (R : ℝ) (k : ℕ) : Tame2 R (fK k) :=
  (((Tame2.const _ 1).sub (blend_tame2 R)).mul (tame2_interiorK R k)).congr fun _ _ => rfl

lemma tame2_fW (R : ℝ) : Tame2 R fW :=
  (((Tame2.const _ 1).sub (blend_tame2 R)).mul (tame2_wallF R)).congr fun _ _ => rfl

/-- The matched stream = Σ_k (z − center)^k fK_k − fW + extC z. -/
lemma matchedC_split (z : ℂ) (y : ℝ × ℝ) :
    Karman.BaseC.matchedC z y.1 y.2 =
      (∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k * ((fK k y : ℝ) : ℂ) - ((fW y : ℝ) : ℂ)) + extC z y := by
  have e : ((1 - rise (bx 167) (bx 174) y.1 : ℝ) : ℂ) * Karman.BaseC.interiorC z y.1 y.2 =
      ∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k * ((fK k y : ℝ) : ℂ) - ((fW y : ℝ) : ℂ) := by
    rw [Karman.BaseC.interiorC_eq, mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [fK, Complex.ofReal_mul]
      ring
    · simp only [fW, Complex.ofReal_mul]
  unfold Karman.BaseC.matchedC extC
  dsimp only
  rw [e]

/-- Line derivative of D f along ξ, for f C² at q. -/
lemma hasDerivAt_line1 {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h2 : ContDiffAt ℝ 2 f q) :
    HasDerivAt (fun s => fderiv ℝ f (s, q.2) ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ (fderiv ℝ f) q ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ))) q.1 := by
  have hline : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hF : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) q :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hD := hF.comp_hasDerivAt q.1 hline
  have := hD.clm_apply (hasDerivAt_const q.1 ((1 : ℝ), (0 : ℝ)))
  simpa using this

lemma hasDerivAt_line2 {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h2 : ContDiffAt ℝ 2 f q) :
    HasDerivAt (fun t => fderiv ℝ f (q.1, t) ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ (fderiv ℝ f) q ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ))) q.2 := by
  have hline : HasDerivAt (fun t : ℝ => (q.1, t)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hF : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) q :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hD := hF.comp_hasDerivAt q.2 hline
  have := hD.clm_apply (hasDerivAt_const q.2 ((0 : ℝ), (1 : ℝ)))
  simpa using this

/-- |D²f(q)(v, v)| ≤ ‖D²f(q)‖ for a unit vector v. -/
lemma abs_fderiv2_le (f : ℝ × ℝ → ℝ) (q v : ℝ × ℝ) (hv : ‖v‖ = 1) :
    |fderiv ℝ (fderiv ℝ f) q v v| ≤ ‖iteratedFDeriv ℝ 2 f q‖ := by
  rw [← norm_fderiv_fderiv_eq, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ (fderiv ℝ f) q v v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) q v‖ * ‖v‖ := (fderiv ℝ (fderiv ℝ f) q v).le_opNorm v
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) q‖ * ‖v‖ * ‖v‖ := by
        gcongr; exact (fderiv ℝ (fderiv ℝ f) q).le_opNorm v
    _ = ‖fderiv ℝ (fderiv ℝ f) q‖ := by rw [hv, mul_one, mul_one]


/-- The interior polynomial part of the matched stream. -/
def polyI (z : ℂ) (y : ℝ × ℝ) : ℂ :=
  ∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k * ((fK k y : ℝ) : ℂ) - ((fW y : ℝ) : ℂ)

/-- Its line second derivative in direction v at q (a polynomial in z). -/
def polyL (z : ℂ) (q v : ℝ × ℝ) : ℂ :=
  ∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k * ((fderiv ℝ (fderiv ℝ (fK k)) q v v : ℝ) : ℂ) -
    ((fderiv ℝ (fderiv ℝ fW) q v v : ℝ) : ℂ)

lemma differentiable_polyL (q v : ℝ × ℝ) : Differentiable ℂ (fun z => polyL z q v) := by
  unfold polyL; fun_prop

lemma norm_polyL_le {z : ℂ} {q v : ℝ × ℝ} {ρ Cw : ℝ} {Ck : ℕ → ℝ} (hz : ‖z - (center : ℂ)‖ ≤ ρ)
    (hv : ‖v‖ = 1) (hk : ∀ k ∈ Finset.range 6, ‖iteratedFDeriv ℝ 2 (fK k) q‖ ≤ Ck k)
    (hw : ‖iteratedFDeriv ℝ 2 fW q‖ ≤ Cw) :
    ‖polyL z q v‖ ≤ ∑ k ∈ Finset.range 6, ρ ^ k * Ck k + Cw := by
  unfold polyL
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k hk' => ?_)) ?_)
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k) ((abs_fderiv2_le _ q v hv).trans (hk k hk'))
      (abs_nonneg _) (pow_nonneg ((norm_nonneg _).trans hz) _)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_fderiv2_le _ q v hv).trans hw

lemma hasFDerivAt_polyI (z : ℂ) {y : ℝ × ℝ} (hk : ∀ k ∈ Finset.range 6, DifferentiableAt ℝ (fK k) y)
    (hw : DifferentiableAt ℝ fW y) :
    HasFDerivAt (polyI z) (∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k •
      Complex.ofRealCLM.comp (fderiv ℝ (fK k) y) - Complex.ofRealCLM.comp (fderiv ℝ fW y)) y := by
  have hI : ∀ k ∈ Finset.range 6, HasFDerivAt (fun p => ((fK k p : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fK k) y)) y := fun k hk' =>
    Complex.ofRealCLM.hasFDerivAt.comp y (hk k hk').hasFDerivAt
  have hW : HasFDerivAt (fun p => ((fW p : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ fW y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hw.hasFDerivAt
  exact (HasFDerivAt.sum fun k hk' => (hI k hk').const_mul _).sub hW

lemma fderiv_polyI_apply (z : ℂ) {y : ℝ × ℝ} (hk : ∀ k ∈ Finset.range 6, DifferentiableAt ℝ (fK k) y)
    (hw : DifferentiableAt ℝ fW y) (v : ℝ × ℝ) :
    fderiv ℝ (polyI z) y v = ∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k * ((fderiv ℝ (fK k) y v : ℝ) : ℂ) -
      ((fderiv ℝ fW y v : ℝ) : ℂ) := by
  rw [(hasFDerivAt_polyI z hk hw).fderiv]
  simp

lemma eventually_diff_pieces {q : ℝ × ℝ} (h2k : ∀ k ∈ Finset.range 6, ContDiffAt ℝ 2 (fK k) q)
    (h2w : ContDiffAt ℝ 2 fW q) :
    ∀ᶠ y in 𝓝 q, (∀ k ∈ Finset.range 6, DifferentiableAt ℝ (fK k) y) ∧ DifferentiableAt ℝ fW y :=
  ((eventually_all_finset _).2 fun k hk => ((h2k k hk).eventually (by simp)).mono
    fun _ hy => hy.differentiableAt (by norm_num)).and
    ((h2w.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num))

lemma line_poly1 (z : ℂ) {q : ℝ × ℝ} (h2k : ∀ k ∈ Finset.range 6, ContDiffAt ℝ 2 (fK k) q)
    (h2w : ContDiffAt ℝ 2 fW q) :
    HasDerivAt (fun s => fderiv ℝ (polyI z) (s, q.2) ((1 : ℝ), (0 : ℝ))) (polyL z q ((1 : ℝ), (0 : ℝ))) q.1 := by
  have hl : Tendsto (fun s : ℝ => (s, q.2)) (𝓝 q.1) (𝓝 q) :=
    (continuous_id.prodMk continuous_const).tendsto q.1
  have hexp : HasDerivAt (fun s => ∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k *
      ((fderiv ℝ (fK k) (s, q.2) ((1 : ℝ), (0 : ℝ)) : ℝ) : ℂ) - ((fderiv ℝ fW (s, q.2) ((1 : ℝ), (0 : ℝ)) : ℝ) : ℂ))
      (polyL z q ((1 : ℝ), (0 : ℝ))) q.1 :=
    (HasDerivAt.sum fun k hk => (hasDerivAt_line1 (h2k k hk)).ofReal_comp.const_mul _).sub
      (hasDerivAt_line1 h2w).ofReal_comp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [hl.eventually (eventually_diff_pieces h2k h2w)] with s hs
  exact fderiv_polyI_apply z hs.1 hs.2 _

lemma line_poly2 (z : ℂ) {q : ℝ × ℝ} (h2k : ∀ k ∈ Finset.range 6, ContDiffAt ℝ 2 (fK k) q)
    (h2w : ContDiffAt ℝ 2 fW q) :
    HasDerivAt (fun t => fderiv ℝ (polyI z) (q.1, t) ((0 : ℝ), (1 : ℝ))) (polyL z q ((0 : ℝ), (1 : ℝ))) q.2 := by
  have hl : Tendsto (fun t : ℝ => (q.1, t)) (𝓝 q.2) (𝓝 q) :=
    (continuous_const.prodMk continuous_id).tendsto q.2
  have hexp : HasDerivAt (fun t => ∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k *
      ((fderiv ℝ (fK k) (q.1, t) ((0 : ℝ), (1 : ℝ)) : ℝ) : ℂ) - ((fderiv ℝ fW (q.1, t) ((0 : ℝ), (1 : ℝ)) : ℝ) : ℂ))
      (polyL z q ((0 : ℝ), (1 : ℝ))) q.2 :=
    (HasDerivAt.sum fun k hk => (hasDerivAt_line2 (h2k k hk)).ofReal_comp.const_mul _).sub
      (hasDerivAt_line2 h2w).ofReal_comp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [hl.eventually (eventually_diff_pieces h2k h2w)] with t ht
  exact fderiv_polyI_apply z ht.1 ht.2 _

/-- At a point where the matched stream is differentiable nearby and the interior pieces are C²:
lap2 = (interior polynomial, two directions) + lapL of the exterior piece. -/
lemma lap2_split {z : ℂ} {q : ℝ × ℝ}
    (hM : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ (fun y : ℝ × ℝ => Karman.BaseC.matchedC z y.1 y.2) y)
    (h2k : ∀ k ∈ Finset.range 6, ContDiffAt ℝ 2 (fK k) q) (h2w : ContDiffAt ℝ 2 fW q)
    (he1 : DifferentiableAt ℝ (fun s => fderiv ℝ (extC z) (s, q.2) ((1 : ℝ), (0 : ℝ))) q.1)
    (he2 : DifferentiableAt ℝ (fun t => fderiv ℝ (extC z) (q.1, t) ((0 : ℝ), (1 : ℝ))) q.2) :
    DifferentiableAt ℝ (fun s => dirC ((1 : ℝ), (0 : ℝ)) z (s, q.2)) q.1 ∧
      DifferentiableAt ℝ (fun t => dirC ((0 : ℝ), (1 : ℝ)) z (q.1, t)) q.2 ∧
      lap2 z q = polyL z q ((1 : ℝ), (0 : ℝ)) + polyL z q ((0 : ℝ), (1 : ℝ)) + lapL (extC z) q := by
  have hP : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ (polyI z) y := by
    filter_upwards [eventually_diff_pieces h2k h2w] with y hy
    exact (hasFDerivAt_polyI z hy.1 hy.2).differentiableAt
  have hF : (fun y : ℝ × ℝ => Karman.BaseC.matchedC z y.1 y.2) = fun y => polyI z y + extC z y :=
    funext fun y => matchedC_split z y
  have hE : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ (extC z) y := by
    filter_upwards [hM, hP] with y a b
    have e : extC z = fun y => Karman.BaseC.matchedC z y.1 y.2 - polyI z y :=
      funext fun y => by rw [matchedC_split]; unfold polyI; ring
    rw [e]; exact a.sub b
  have hsplit : ∀ᶠ y in 𝓝 q, fderiv ℝ (fun y : ℝ × ℝ => Karman.BaseC.matchedC z y.1 y.2) y =
      fderiv ℝ (polyI z) y + fderiv ℝ (extC z) y := by
    filter_upwards [hP, hE] with y a b
    rw [hF]; exact fderiv_add a b
  have hl1 : Tendsto (fun s : ℝ => (s, q.2)) (𝓝 q.1) (𝓝 q) :=
    (continuous_id.prodMk continuous_const).tendsto q.1
  have hl2 : Tendsto (fun t : ℝ => (q.1, t)) (𝓝 q.2) (𝓝 q) :=
    (continuous_const.prodMk continuous_id).tendsto q.2
  have l1 : (fun s => dirC ((1 : ℝ), (0 : ℝ)) z (s, q.2)) =ᶠ[𝓝 q.1] fun s =>
      fderiv ℝ (polyI z) (s, q.2) ((1 : ℝ), (0 : ℝ)) + fderiv ℝ (extC z) (s, q.2) ((1 : ℝ), (0 : ℝ)) := by
    filter_upwards [hl1.eventually hsplit] with s hs
    unfold dirC; rw [hs]; rfl
  have l2 : (fun t => dirC ((0 : ℝ), (1 : ℝ)) z (q.1, t)) =ᶠ[𝓝 q.2] fun t =>
      fderiv ℝ (polyI z) (q.1, t) ((0 : ℝ), (1 : ℝ)) + fderiv ℝ (extC z) (q.1, t) ((0 : ℝ), (1 : ℝ)) := by
    filter_upwards [hl2.eventually hsplit] with t ht
    unfold dirC; rw [ht]; rfl
  have d1 := ((line_poly1 z h2k h2w).add he1.hasDerivAt).congr_of_eventuallyEq l1
  have d2 := ((line_poly2 z h2k h2w).add he2.hasDerivAt).congr_of_eventuallyEq l2
  refine ⟨d1.differentiableAt, d2.differentiableAt, ?_⟩
  unfold lap2
  rw [d1.deriv, d2.deriv]
  unfold lapL
  ring

/-- **`LapHolo` from its exterior part.** The interior part is proved: a polynomial in z with z-free
spline coefficients that are C² off finitely many lines with bounded second derivatives (`tame2_fK`,
`tame2_fW`). -/
theorem lapHolo_of_ext (H : LapHoloExt) : LapHolo := by
  obtain ⟨R₁, hR₁, K1, K2, M, hE⟩ := H
  have hR2 : (0 : ℝ) < LC / 2 := half_pos lc_pos
  obtain ⟨Kξ, Kθ, C0, -, hT⟩ := Karman.BaseC.tameH_matched hR2 (half_lt_self lc_pos)
  have hk := fun k => tame2_fK TrialStream.ξL k
  choose A B Ck hCk hk using hk
  obtain ⟨Aw, Bw, Cw, hCw, hw⟩ := tame2_fW TrialStream.ξL
  set R : ℝ := min R₁ (LC / 2) with hRdef
  have hR : 0 < R := lt_min hR₁ hR2
  set ρ : ℝ := R + |LC - Karman.Wake.Base.center| with hρ
  refine ⟨R, hR, ((Finset.range 6).biUnion A ∪ Aw) ∪ (Kξ ∪ K1),
    ((Finset.range 6).biUnion B ∪ Bw) ∪ (Kθ ∪ K2),
    2 * (∑ k ∈ Finset.range 6, ρ ^ k * Ck k + Cw) + M, fun q hq h1 h2 => ?_⟩
  have hA : ∀ k ∈ Finset.range 6, q.1 ∉ A k := fun k hk' h =>
    h1 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, hk', h⟩)))
  have hB : ∀ k ∈ Finset.range 6, q.2 ∉ B k := fun k hk' h =>
    h2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, hk', h⟩)))
  have hAw : q.1 ∉ Aw := fun h => h1 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hBw : q.2 ∉ Bw := fun h => h2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hKξ : q.1 ∉ Kξ := fun h => h1 (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hKθ : q.2 ∉ Kθ := fun h => h2 (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hK1 : q.1 ∉ K1 := fun h => h1 (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hK2 : q.2 ∉ K2 := fun h => h2 (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have h2k : ∀ k ∈ Finset.range 6, ContDiffAt ℝ 2 (fK k) q := fun k hk' =>
    (hk k q hq (hA k hk') (hB k hk')).1
  have h2w : ContDiffAt ℝ 2 fW q := (hw q hq hAw hBw).1
  obtain ⟨hEd, hEh, hEb⟩ := hE q hq hK1 hK2
  have hsub1 : ball (LC : ℂ) R ⊆ ball (LC : ℂ) R₁ := ball_subset_ball (min_le_left _ _)
  have hsub2 : ball (LC : ℂ) R ⊆ ball (LC : ℂ) (LC / 2) := ball_subset_ball (min_le_right _ _)
  have hM : ∀ z ∈ ball (LC : ℂ) R,
      ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ (fun y : ℝ × ℝ => Karman.BaseC.matchedC z y.1 y.2) y := by
    intro z hz
    filter_upwards [isOpen_strip.mem_nhds hq,
      (continuous_fst.tendsto q).eventually (Kξ.finite_toSet.isClosed.isOpen_compl.mem_nhds hKξ),
      (continuous_snd.tendsto q).eventually (Kθ.finite_toSet.isClosed.isOpen_compl.mem_nhds hKθ)]
      with y hy a b
    exact ((hT y hy a b).2.2 z (hsub2 hz)).1
  have hsp : ∀ z ∈ ball (LC : ℂ) R, _ := fun z hz =>
    lap2_split (hM z hz) h2k h2w (hEd z (hsub1 hz)).1 (hEd z (hsub1 hz)).2
  refine ⟨fun z hz => ⟨(hsp z hz).1, (hsp z hz).2.1⟩, ?_, ?_⟩
  · exact ((((differentiable_polyL q _).add (differentiable_polyL q _)).differentiableOn).add
      (hEh.mono hsub1)).congr fun z hz => (hsp z hz).2.2
  · intro hξ z hz
    have hzc : ‖z - (center : ℂ)‖ ≤ ρ := by
      have h1' : ‖z - (LC : ℂ)‖ < R := by rw [← dist_eq_norm]; exact hz
      have h2' : ‖(LC : ℂ) - (center : ℂ)‖ = |LC - Karman.Wake.Base.center| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc ‖z - (center : ℂ)‖ = ‖(z - (LC : ℂ)) + ((LC : ℂ) - (center : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (LC : ℂ)‖ + ‖(LC : ℂ) - (center : ℂ)‖ := norm_add_le _ _
        _ ≤ ρ := by rw [h2', hρ]; linarith
    have hbk : ∀ k ∈ Finset.range 6, ‖iteratedFDeriv ℝ 2 (fK k) q‖ ≤ Ck k := fun k hk' =>
      (hk k q hq (hA k hk') (hB k hk')).2 hξ 2 le_rfl
    have hbw : ‖iteratedFDeriv ℝ 2 fW q‖ ≤ Cw := (hw q hq hAw hBw).2 hξ 2 le_rfl
    rw [(hsp z hz).2.2]
    have n1 := norm_polyL_le (v := ((1 : ℝ), (0 : ℝ))) hzc (by simp) hbk hbw
    have n2 := norm_polyL_le (v := ((0 : ℝ), (1 : ℝ))) hzc (by simp) hbk hbw
    have n3 := hEb hξ z (hsub1 hz)
    calc _ ≤ ‖polyL z q ((1 : ℝ), (0 : ℝ)) + polyL z q ((0 : ℝ), (1 : ℝ))‖ + ‖lapL (extC z) q‖ :=
          norm_add_le _ _
      _ ≤ (‖polyL z q ((1 : ℝ), (0 : ℝ))‖ + ‖polyL z q ((0 : ℝ), (1 : ℝ))‖) + ‖lapL (extC z) q‖ :=
          by linarith [norm_add_le (polyL z q ((1 : ℝ), (0 : ℝ))) (polyL z q ((0 : ℝ), (1 : ℝ)))]
      _ ≤ _ := by linarith

/-- `BaseLocOpen` from the exterior input alone. -/
theorem baseLocOpen_of_lapHoloExt (H : LapHoloExt) : BaseLocOpen :=
  Karman.Wake.Base.baseLocOpen_of_lapHolo (lapHolo_of_ext H)

end Karman.Wake.Stress

#print axioms Karman.Wake.Stress.baseFieldAt_rep
#print axioms Karman.Wake.Stress.deriv_baseFieldAt
#print axioms Karman.Wake.Stress.loc_lam
#print axioms Karman.Wake.Base.baseLocOpenLam_of_nine
#print axioms Karman.Wake.Base.baseLocOpen_of_nine
#print axioms Karman.Wake.Stress.baseLap_rep
#print axioms Karman.Wake.Stress.loc_nine_of_lapHolo
#print axioms Karman.Wake.Base.baseLocOpen_of_lapHolo
#print axioms Karman.Wake.Stress.matchedC_split
#print axioms Karman.Wake.Stress.tame2_fK
#print axioms Karman.Wake.Stress.tame2_fW
#print axioms Karman.Wake.Stress.lap2_split
#print axioms Karman.Wake.Stress.lapHolo_of_ext
#print axioms Karman.Wake.Stress.baseLocOpen_of_lapHoloExt
