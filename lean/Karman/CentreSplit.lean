import Karman.CentreBand
import Karman.BaseVariation
import Karman.BaseExtra
import Karman.MoveInnerC4

/-! # The comparison split `centreSplit` for the real and the frozen trial pencils

`paper.tex` §14.1, the display |⟨(𝓛 − A)x, w⟩| ≤ (D‖x‖ + M‖x‖₂)‖w‖ and the paragraph after it. The centre operator
is the pencil of `ConcretePencil.lean` at λ = λ_c, g = 0, μ̂ = 8.5561i:

  `centreB = 𝒦 + 8.5561i·𝒩 + λ_c·𝒯(e₁ + C(λ_c))`.

For a pencil `A` (real at λ = x, or frozen at centre l and complex λ = z) and `t` in the unit disc,

  `A.op t − centreB = R₁ + R₂`,  `R₁ = λ_c·𝒯(1_{r<1600} φ)`,
  `R₂ = (λ_c/λ − 1)𝒦 + (ν₀ + ν₁(λ − λ_c) + t_* t − 8.5561i)𝒩 + λ_c·[base change] + λ_c·𝒯(1_{r≥1600} φ)`,

with φ the Lipschitz representative of the steady correction g. `R₁` goes through the fourth norm
(`Move.Sym.transOp_le_L4`, `inner_L4_of_c4`, 66.5·(8κ)^{-1/4} ≤ 92). In `R₂` the transport terms are bounded against
the gradient seminorm of the test field and the mass seminorm of the argument: |⟨w, 𝒯(b)v⟩| ≤ M‖∇w‖‖v‖₂ when
|b|₂ ≤ M (`transOp_le_grad_mass`; this is the form the reserve on ‖∇w‖² absorbs). The base change is bounded by the
(b) premise `BaseChangeCertified`; in the frozen case the real change C(l) − C(λ_c) and the complex
C(z) − C(l) are combined into 𝒯_ℂ(C(z) − C(λ_c)) before splitting into real and imaginary parts (factor 2:
2·.304937·.0191 + λ_c·2e-6 ≤ .32·.03901 + λ_c·3.4e-6).
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Metric Filter

/-! ## Definitions -/

/-- The centre operator A of §14.1: the pencil at λ = λ_c, g = 0, μ̂ = 8.5561i. -/
def centreB : VK.E₁ →L[ℂ] VK.E₁ :=
  VK.gradOp (rotKappa 1) + ((8.5561 : ℂ) * Complex.I) • VK.massOp (rotKappa 1) + (LC : ℂ) • baseTransport LC

/-- (b) premise, ledger S4 (`notes/lean/base-change-premise.md`). For x ∈ Ω and complex |w − λ_c| ≤ .04,
λ_c ‖C(w)(x) − C(λ_c)(x)‖₂ ≤ .304937 |w − λ_c| (Euclidean norm of the 2-vector): `far.hpp` `Change::addcell` (`v`)
via `outer.cpp` on strips 0–166 (.305391, `repaired/outer.log`), `sharp.py:23-25` (·469.3/470 < .304937); the join
and r ≥ 179000 by `wake.cpp:167-172` (.134557, `repaired/wake.log`); karman fb00dd7. The exterior part uses the
order-0/1 constant .008, a written estimate of `base.md` ("Change of base over the parameter disc") entered as a
literal in `wake.cpp:167`, not computed by the program. The identification of the program's field with
`Base.baseFlowC` is read, not proved (as for `BaseExtraCertified`). BLOCKED: certified computation plus the written
exterior estimate. -/
def BaseChangeCertified : Prop :=
  ∀ᵐ x ∂(volume : Measure Point), x ∈ Ω → ∀ w ∈ closedBall (LC : ℂ) 0.04,
    LC * vnorm (fun k => Base.baseFlowC w x k - Base.baseFlowC (LC : ℂ) x k) ≤ 0.304937 * ‖w - LC‖

/-- The steady correction g with a Lipschitz representative φ: the clauses of `SteadyField` (`RemAssembly.lean`),
with the paper's constants 2·10⁻⁷ (energy on 1 < r < 1600) and 2·10⁻⁶ (pointwise for r ≥ 1600). -/
structure SteadyCmp (g φ : Point → Idx → ℝ) : Prop where
  meas_g : Measurable g
  bdd_g : ∃ B : ℝ, ∀ x k, |g x k| ≤ B
  meas : Measurable φ
  bdd : ∃ B : ℝ, ∀ x k, |φ x k| ≤ B
  lip : ∃ K : NNReal, LipschitzWith K φ
  wall : ∀ x, radius x = 1 → φ x = 0
  ae : φ =ᵐ[dx] g
  energy : ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ 0.0000002 ^ 2
  outer : ∀ x, x ∉ innerSet → φ x 0 ^ 2 + φ x 1 ^ 2 ≤ 0.000002 ^ 2

/-! ## Transport against the gradient and mass seminorms -/

namespace VK
open UniformSpace

/-- **Transport pairing against ‖∇w‖ and ‖v‖₂.** If |b|₂ ≤ M pointwise, |⟨w, 𝒯(b)v⟩| ≤ M‖γ w‖‖ι v‖. -/
theorem transOp_le_grad_mass (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, b x 0 ^ 2 + b x 1 ^ 2 ≤ M ^ 2) (v z : E₁) :
    ‖inner ℂ z (transOp (rotKappa 1) b hb B hB v)‖ ≤
      M * ‖γ (rotKappa 1) z‖ * ‖ι (rotKappa 1) v‖ := by
  set κ := rotKappa 1
  have hcl : IsClosed {p : Completion (TestSol κ) × Completion (TestSol κ) |
      ‖inner ℂ (p.2 : Vκ κ) (transOp κ b hb B hB p.1)‖ ≤ M * ‖γ κ p.2‖ * ‖ι κ p.1‖} := by
    refine isClosed_le ?_ ?_
    · exact (continuous_snd.inner ((transOp κ b hb B hB).continuous.comp continuous_fst)).norm
    · exact (continuous_const.mul ((γ κ).continuous.comp continuous_snd).norm).mul
        ((ι κ).continuous.comp continuous_fst).norm
  refine Completion.induction_on₂ (p := fun v z : Completion (TestSol κ) =>
    ‖inner ℂ (z : Vκ κ) (transOp κ b hb B hB v)‖ ≤ M * ‖γ κ z‖ * ‖ι κ v‖) v z hcl fun u w => ?_
  change ‖inner ℂ (toVκ κ w) (transOp κ b hb B hB (toVκ κ u))‖ ≤
    M * ‖γ κ (toVκ κ w)‖ * ‖ι κ (toVκ κ u)‖
  rw [γ_toVκ, γ₀_apply, ι_toVκ, ι₀_apply, inner_transOp_toVκ, norm_neg]
  have h := Move.Sym.pair_int_le w.lip u.lip (fun k => (measurable_pi_apply k).comp hb) hB Set.univ
  simp only [Measure.restrict_univ] at h
  simp only [Fintype.sum_prod_type, bvec_apply] at h
  rw [← norm_γ₀ₗ_sq, Real.sqrt_sq (norm_nonneg _)] at h
  refine h.trans ?_
  rw [mul_assoc, mul_comm M, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.sqrt_sq hM0, ← Real.sqrt_sq (norm_nonneg (ι₀ₗ κ u)), ← Real.sqrt_mul (sq_nonneg _),
    norm_ι₀ₗ_sq, mul_comm _ (M ^ 2), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_ (ae_of_all _ fun x => ?_))
  · obtain ⟨C, hC⟩ := u.lip.bound
    have hum : ∀ k, Measurable fun x => u.val x k := fun k =>
      ((continuous_apply k).comp u.lip.continuous).measurable
    have hI : Integrable (fun x => M ^ 2 * ∑ k : Idx, ‖u.val x k‖ ^ 2) volume := by
      refine Move.Sym.integrable_of_bounded_cpt_re (C := M ^ 2 * (2 * C ^ 2))
        ((Finset.measurable_sum _ fun k _ => (hum k).norm.pow_const 2).const_mul _).aestronglyMeasurable
        (fun x => ?_) u.lip.2.1 (fun x hx => by simp [(vanish hx).1])
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)), Fin.sum_univ_two]
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (hC 0 x) 2
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC 1 x) 2
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M)
    exact hI.restrict
  · simp only [Fin.sum_univ_two]
    exact mul_le_mul_of_nonneg_right (hM x) (add_nonneg (sq_nonneg _) (sq_nonneg _))

end VK

lemma abs_le_of_sq_sum {a b M : ℝ} (hM0 : 0 ≤ M) (h : a ^ 2 + b ^ 2 ≤ M ^ 2) : |a| ≤ M ∧ |b| ≤ M := by
  constructor
  · have : a ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg b]
    simpa [abs_of_nonneg hM0] using sq_le_sq.1 this
  · have : b ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg a]
    simpa [abs_of_nonneg hM0] using sq_le_sq.1 this

/-- The a.e. form: if |b|₂ ≤ M a.e. on Ω, |⟨w, 𝒯_ae(b)v⟩| ≤ M‖γ w‖‖ι v‖. -/
theorem transOpAE_le_grad_mass {b : Point → Idx → ℝ} (hb : Measurable b) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂dx, b x 0 ^ 2 + b x 1 ^ 2 ≤ M ^ 2) (v w : VK.E₁) :
    ‖inner ℂ w (transOpAE b v)‖ ≤ M * gSemi w * mSemi v := by
  set S := {x | b x 0 ^ 2 + b x 1 ^ 2 ≤ M ^ 2}
  have hS : MeasurableSet S :=
    measurableSet_le ((((measurable_pi_apply 0).comp hb).pow_const 2).add
      (((measurable_pi_apply 1).comp hb).pow_const 2)) measurable_const
  have hk : ∀ x ∈ S, ∀ k, |b x k| ≤ M := by
    intro x hx
    have h := abs_le_of_sq_sum hM0 hx
    rw [Fin.forall_fin_two]; exact h
  have hm0 : Measurable (S.indicator b) := hb.indicator hS
  have hbd : ∀ x k, |S.indicator b x k| ≤ M := fun x k => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hk x hx k
    · rw [Set.indicator_of_notMem hx]; simpa using hM0
  have hpt : ∀ x, S.indicator b x 0 ^ 2 + S.indicator b x 1 ^ 2 ≤ M ^ 2 := fun x => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hx
    · rw [Set.indicator_of_notMem hx]; simpa using sq_nonneg M
  have hae : S.indicator b =ᵐ[dx] b := by
    filter_upwards [hM] with x hx
    rw [Set.indicator_of_mem (show x ∈ S from hx)]
  have hess : ∀ᵐ x ∂dx, ∀ k, |b x k| ≤ M := by
    filter_upwards [hM] with x hx
    exact hk x hx
  rw [transOpAE_eq hb hess hm0 hbd hae]
  exact VK.transOp_le_grad_mass _ hm0 M hbd hM0 hpt v w

lemma norm_le_vnorm (v : Idx → ℂ) (k : Idx) : ‖v k‖ ≤ vnorm v := by
  have hk : ‖v k‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    revert k; rw [Fin.forall_fin_two]
    exact ⟨by nlinarith [sq_nonneg ‖v 1‖], by nlinarith [sq_nonneg ‖v 0‖]⟩
  have := Real.abs_le_sqrt hk
  rwa [abs_of_nonneg (norm_nonneg _)] at this

lemma sq_le_of_vnorm_le {v : Idx → ℂ} {M : ℝ} (hM0 : 0 ≤ M) (h : vnorm v ≤ M) :
    ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 ≤ M ^ 2 := by
  rw [← vnorm_sq]
  exact pow_le_pow_left₀ (vnorm_nonneg v) h 2

/-- The complex form, factor 2: if |β|₂ ≤ M a.e. on Ω, |⟨w, 𝒯_ℂ(β)v⟩| ≤ 2M‖γ w‖‖ι v‖. -/
theorem transOpCAE_le_grad_mass {β : Point → Idx → ℂ} (hβ : Measurable β) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂dx, vnorm (β x) ≤ M) (v w : VK.E₁) :
    ‖inner ℂ w (transOpCAE β v)‖ ≤ 2 * M * gSemi w * mSemi v := by
  have hre : Measurable (fun x k => (β x k).re) :=
    measurable_pi_lambda _ fun k => Complex.measurable_re.comp ((measurable_pi_apply k).comp hβ)
  have him : Measurable (fun x k => (β x k).im) :=
    measurable_pi_lambda _ fun k => Complex.measurable_im.comp ((measurable_pi_apply k).comp hβ)
  have hsq : ∀ᵐ x ∂dx, ‖β x 0‖ ^ 2 + ‖β x 1‖ ^ 2 ≤ M ^ 2 := by
    filter_upwards [hM] with x hx
    exact sq_le_of_vnorm_le hM0 hx
  have hreM : ∀ᵐ x ∂dx, (β x 0).re ^ 2 + (β x 1).re ^ 2 ≤ M ^ 2 := by
    filter_upwards [hsq] with x hx
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (β x 0)) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (β x 1)) 2
    rw [sq_abs] at h0 h1
    linarith
  have himM : ∀ᵐ x ∂dx, (β x 0).im ^ 2 + (β x 1).im ^ 2 ≤ M ^ 2 := by
    filter_upwards [hsq] with x hx
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (β x 0)) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (β x 1)) 2
    rw [sq_abs] at h0 h1
    linarith
  have a1 := transOpAE_le_grad_mass hre hM0 hreM v w
  have a2 := transOpAE_le_grad_mass him hM0 himM v w
  rw [transOpCAE, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
    inner_smul_right]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  linarith

/-! ## Linearity of `transOpAE` -/

/-- A bounded representative of an essentially bounded field. -/
lemma transOpAE_rep {b : Point → Idx → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ᵐ x ∂dx, ∀ k, |b x k| ≤ B) :
    ∃ b₀ : Point → Idx → ℝ, Measurable b₀ ∧ (∃ B₀ : ℝ, ∀ x k, |b₀ x k| ≤ B₀) ∧ b₀ =ᵐ[dx] b ∧
      transOpAE b = transOpOf b₀ := by
  set S := {x | ∀ k, |b x k| ≤ B}
  have hm : Measurable (S.indicator b) := hb.indicator (measurableSet_bounded hb B)
  have hbd : ∀ x k, |S.indicator b x k| ≤ max B 0 := fun x k => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact (hx k).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx]; simp
  have hae : S.indicator b =ᵐ[dx] b := by
    filter_upwards [hB] with x hx
    rw [Set.indicator_of_mem (show x ∈ S from hx)]
  refine ⟨S.indicator b, hm, ⟨_, hbd⟩, hae, ?_⟩
  rw [transOpAE_eq hb hB hm hbd hae, transOpOf_eq hm hbd]

theorem transOpAE_add_ae {b₁ b₂ b₃ : Point → Idx → ℝ} (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hb₃ : Measurable b₃) {B₁ B₂ : ℝ} (hB₁ : ∀ᵐ x ∂dx, ∀ k, |b₁ x k| ≤ B₁)
    (hB₂ : ∀ᵐ x ∂dx, ∀ k, |b₂ x k| ≤ B₂) (h : ∀ᵐ x ∂dx, ∀ k, b₃ x k = b₁ x k + b₂ x k) :
    transOpAE b₁ + transOpAE b₂ = transOpAE b₃ := by
  obtain ⟨c₁, hc₁, ⟨C₁, hC₁⟩, he₁, hT₁⟩ := transOpAE_rep hb₁ hB₁
  obtain ⟨c₂, hc₂, ⟨C₂, hC₂⟩, he₂, hT₂⟩ := transOpAE_rep hb₂ hB₂
  have hC : ∀ x k, |(c₁ + c₂) x k| ≤ C₁ + C₂ := fun x k =>
    (abs_add_le _ _).trans (add_le_add (hC₁ x k) (hC₂ x k))
  have he : c₁ + c₂ =ᵐ[dx] b₃ := by
    filter_upwards [he₁, he₂, h] with x h1 h2 h3
    funext k
    simp only [Pi.add_apply, h3 k, h1, h2]
  have hB₃ : ∀ᵐ x ∂dx, ∀ k, |b₃ x k| ≤ C₁ + C₂ := by
    filter_upwards [he] with x hx k
    rw [← hx]; exact hC x k
  rw [hT₁, hT₂, ← transOpOf_add hc₁ hc₂ hC₁ hC₂, transOpAE_eq hb₃ hB₃ (hc₁.add hc₂) hC he,
    transOpOf_eq (hc₁.add hc₂) hC]

/-- 𝒯(e₁ + C(a)) − 𝒯(e₁ + C(b)) = 𝒯(transportField a − transportField b). -/
lemma baseTransport_sub (a b : ℝ) :
    baseTransport a - baseTransport b = transOpOf (transportField a - transportField b) := by
  have hB : ∀ x k, |(transportField a - transportField b) x k| ≤ (1 + baseBound a) + (1 + baseBound b) :=
    fun x k => (abs_sub _ _).trans (add_le_add (transportField_le a x k) (transportField_le b x k))
  have hm := (measurable_transportField a).sub (measurable_transportField b)
  have e : transportField a = transportField b + (transportField a - transportField b) := by abel
  have h := transOpOf_add (measurable_transportField b) hm (transportField_le b) hB
  rw [← e] at h
  have ha : transOpOf (transportField a) = baseTransport a :=
    transOpOf_eq (measurable_transportField a) (transportField_le a)
  have hb : transOpOf (transportField b) = baseTransport b :=
    transOpOf_eq (measurable_transportField b) (transportField_le b)
  rw [ha, hb] at h
  rw [h]; abel

/-! ## Scalar bounds -/

lemma coefK_le {z : ℂ} (hz : ‖z - LC‖ ≤ 0.03901) : ‖(LC : ℂ) / z - 1‖ ≤ 0.03901 / (LC - 0.03901) := by
  obtain ⟨h1, h2⟩ := LC_gt
  have hLn : ‖(LC : ℂ)‖ = LC := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hzn : LC - 0.03901 ≤ ‖z‖ := by
    have := norm_sub_norm_le (LC : ℂ) z
    rw [hLn, norm_sub_rev] at this
    linarith
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hzn; linarith
  have e : (LC : ℂ) / z - 1 = ((LC : ℂ) - z) / z := by field_simp
  rw [e, norm_div, norm_sub_rev]
  exact div_le_div₀ (by norm_num) hz (by linarith) hzn

lemma norm_NU_sub_le : ‖NU - (8.5561 : ℂ) * Complex.I‖ ≤ 0.000381 := by
  have h : Complex.normSq (NU - (8.5561 : ℂ) * Complex.I) ≤ 0.000381 ^ 2 := by
    simp [Complex.normSq_apply, NU]
    norm_num
  rw [← Real.sqrt_sq (show (0:ℝ) ≤ 0.000381 by norm_num), Complex.norm_def]
  exact Real.sqrt_le_sqrt h

lemma norm_SLOPE_le : ‖SLOPE‖ ≤ 0.10341 := by
  have h : Complex.normSq SLOPE ≤ 0.10341 ^ 2 := by
    simp [Complex.normSq_apply, SLOPE]
    norm_num
  rw [← Real.sqrt_sq (show (0:ℝ) ≤ 0.10341 by norm_num), Complex.norm_def]
  exact Real.sqrt_le_sqrt h

lemma T0_bounds : 0 ≤ T0 ∧ T0 ≤ 0.0012501 := by
  constructor <;> norm_num [T0]

lemma coefN_le {z t : ℂ} (hz : ‖z - LC‖ ≤ 0.03901) (ht : ‖t‖ ≤ 1) :
    ‖NU + SLOPE * (z - LC) + t * (T0 : ℂ) - (8.5561 : ℂ) * Complex.I‖ ≤ 0.005668 := by
  have e : NU + SLOPE * (z - LC) + t * (T0 : ℂ) - (8.5561 : ℂ) * Complex.I =
      (NU - (8.5561 : ℂ) * Complex.I) + SLOPE * (z - LC) + t * (T0 : ℂ) := by ring
  rw [e]
  obtain ⟨hT0, hT1⟩ := T0_bounds
  have h1 := norm_NU_sub_le
  have h2 : ‖SLOPE * (z - LC)‖ ≤ 0.10341 * 0.03901 := by
    rw [norm_mul]; exact mul_le_mul norm_SLOPE_le hz (norm_nonneg _) (by norm_num)
  have h3 : ‖t * (T0 : ℂ)‖ ≤ 1 * 0.0012501 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT0]
    exact mul_le_mul ht hT1 hT0 (by norm_num)
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (NU - (8.5561 : ℂ) * Complex.I) (SLOPE * (z - LC))
  linarith

/-! ## The core split -/

lemma steady_inner_outer {g φ : Point → Idx → ℝ} (hs : SteadyCmp g φ) :
    Measurable (innerSet.indicator φ) ∧ Measurable (innerSetᶜ.indicator φ) ∧
    (∃ B, ∀ x k, |innerSet.indicator φ x k| ≤ B) ∧ (∃ B, ∀ x k, |innerSetᶜ.indicator φ x k| ≤ B) ∧
    transOpOf g = transOpOf (innerSet.indicator φ) + transOpOf (innerSetᶜ.indicator φ) := by
  obtain ⟨B, hB⟩ := hs.bdd
  obtain ⟨Bg, hBg⟩ := hs.bdd_g
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hi := hs.meas.indicator measurableSet_innerSet
  have ho := hs.meas.indicator measurableSet_innerSet.compl
  have bnd : ∀ S : Set Point, ∀ x k, |S.indicator φ x k| ≤ B := fun S x k => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hB x k
    · rw [Set.indicator_of_notMem hx]; simpa using hB0
  have hg : transOpOf g = transOpOf φ := by
    rw [transOpOf_eq hs.meas_g hBg, transOpOf_eq hs.meas hB]
    exact VK.transOp_congr_ae _ _ _ _ _ hs.ae.symm
  refine ⟨hi, ho, ⟨B, bnd _⟩, ⟨B, bnd _⟩, ?_⟩
  rw [hg, ← transOpOf_add hi ho (bnd _) (bnd _), Set.indicator_self_add_compl]

lemma R1_bound {g φ : Point → Idx → ℝ} (hs : SteadyCmp g φ) (v w : VK.E₁) :
    ‖inner ℂ w (((LC : ℂ) • transOpOf (innerSet.indicator φ)) v)‖ ≤ LC * 92 * 0.00000048 * ‖v‖ * ‖w‖ := by
  obtain ⟨hi, -, ⟨B, hB⟩, -, -⟩ := steady_inner_outer hs
  obtain ⟨K, hK⟩ := hs.lip
  obtain ⟨hI, h4⟩ := inner_L4_of_c4 hK hs.wall hs.energy
  have h := Move.Sym.transOp_le_L4 (rotKappa 1) _ hi B hB (A := 66.5 * 0.0000002) (by norm_num) hI h4 v w
  rw [← transOpOf_eq hi hB] at h
  have hc : (66.5 * 0.0000002) * L4.cL4 (rotKappa 1) ≤ 92 * 0.00000048 := by
    have := cL4_rot_le; linarith
  obtain ⟨h1, -⟩ := LC_gt
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  have hp : 0 ≤ ‖w‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h' : ‖inner ℂ w (transOpOf (innerSet.indicator φ) v)‖ ≤ 92 * 0.00000048 * (‖w‖ * ‖v‖) := by
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right hc hp
    linarith
  have := mul_le_mul_of_nonneg_left h' (show 0 ≤ LC by linarith)
  linarith

lemma outer_bound {g φ : Point → Idx → ℝ} (hs : SteadyCmp g φ) (v w : VK.E₁) :
    ‖inner ℂ w (transOpOf (innerSetᶜ.indicator φ) v)‖ ≤ 0.000002 * gSemi w * mSemi v := by
  obtain ⟨-, ho, -, ⟨B, hB⟩, -⟩ := steady_inner_outer hs
  have hpt : ∀ x, innerSetᶜ.indicator φ x 0 ^ 2 + innerSetᶜ.indicator φ x 1 ^ 2 ≤ 0.000002 ^ 2 := fun x => by
    by_cases hx : x ∈ innerSetᶜ
    · rw [Set.indicator_of_mem hx]; exact hs.outer x hx
    · rw [Set.indicator_of_notMem hx]; norm_num
  rw [transOpOf_eq ho hB]
  exact VK.transOp_le_grad_mass _ ho B hB (by norm_num) hpt v w

/-- **The core split.** For a pencil `pencilAt V z W'` with W' = 𝒯(e₁ + C(λ_c)) + D + 𝒯(g), `D` bounded by
`Md·‖∇w‖‖v‖₂`, |z − λ_c| ≤ .03901 and λ_c(Md + 2e-6) ≤ .32·.03901 + λ_c·3.4e-6, `centreSplit` holds. -/
theorem centreSplit_core {g φ : Point → Idx → ℝ} (hs : SteadyCmp g φ) (V : ℕ → ℕ → VK.E₁) (z : ℂ)
    (hz : ‖z - LC‖ ≤ 0.03901) (W' D : VK.E₁ →L[ℂ] VK.E₁) (hW' : W' = baseTransport LC + D + transOpOf g)
    {Md : ℝ} (hD : ∀ v w, ‖inner ℂ w (D v)‖ ≤ Md * gSemi w * mSemi v)
    (hMd : LC * Md + LC * 0.000002 ≤ 0.32 * 0.03901 + LC * 0.0000034) :
    centreSplit (VK.pencilAt V z W') centreB := by
  intro t ht
  rw [mem_closedBall, dist_zero_right] at ht
  obtain ⟨-, -, -, -, hsplit⟩ := steady_inner_outer hs
  set Ti := transOpOf (innerSet.indicator φ)
  set To := transOpOf (innerSetᶜ.indicator φ)
  set K := VK.gradOp (rotKappa 1)
  set N := VK.massOp (rotKappa 1)
  set c₁ : ℂ := (LC : ℂ) / z - 1
  set c₂ : ℂ := NU + SLOPE * (z - LC) + t * (T0 : ℂ) - (8.5561 : ℂ) * Complex.I
  refine ⟨(LC : ℂ) • Ti, c₁ • K + c₂ • N + (LC : ℂ) • D + (LC : ℂ) • To, ?_, R1_bound hs, ?_⟩
  · show VK.pencilL z W' + t • VK.pencilM = _
    rw [VK.pencilL, VK.pencilM, hW', hsplit, centreB]
    simp only [c₁, c₂, K, N]
    module
  · intro v w
    have e : inner ℂ w ((c₁ • K + c₂ • N + (LC : ℂ) • D + (LC : ℂ) • To) v) =
        c₁ * inner ℂ (VK.γ (rotKappa 1) w) (VK.γ (rotKappa 1) v) +
        c₂ * inner ℂ (VK.ι (rotKappa 1) w) (VK.ι (rotKappa 1) v) +
        (LC : ℂ) * inner ℂ w (D v) + (LC : ℂ) * inner ℂ w (To v) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
        inner_smul_right, K, N, VK.inner_gradOp, VK.inner_massOp]
    rw [e]
    obtain ⟨hL1, -⟩ := LC_gt
    have hLn : ‖(LC : ℂ)‖ = LC := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hgw := norm_nonneg (VK.γ (rotKappa 1) w)
    have hgv := norm_nonneg (VK.γ (rotKappa 1) v)
    have hmw := norm_nonneg (VK.ι (rotKappa 1) w)
    have hmv := norm_nonneg (VK.ι (rotKappa 1) v)
    have t1 : ‖c₁ * inner ℂ (VK.γ (rotKappa 1) w) (VK.γ (rotKappa 1) v)‖ ≤
        0.03901 / (LC - 0.03901) * (gSemi w * gSemi v) := by
      rw [norm_mul]
      exact mul_le_mul (coefK_le hz) (norm_inner_le_norm _ _) (norm_nonneg _)
        (div_nonneg (by norm_num) (by linarith))
    have t2 : ‖c₂ * inner ℂ (VK.ι (rotKappa 1) w) (VK.ι (rotKappa 1) v)‖ ≤
        0.005668 * (mSemi w * mSemi v) := by
      rw [norm_mul]
      exact mul_le_mul (coefN_le hz ht) (norm_inner_le_norm _ _) (norm_nonneg _) (by norm_num)
    have t3 : ‖(LC : ℂ) * inner ℂ w (D v)‖ ≤ LC * (Md * gSemi w * mSemi v) := by
      rw [norm_mul, hLn]; exact mul_le_mul_of_nonneg_left (hD v w) (by linarith)
    have t4 : ‖(LC : ℂ) * inner ℂ w (To v)‖ ≤ LC * (0.000002 * gSemi w * mSemi v) := by
      rw [norm_mul, hLn]; exact mul_le_mul_of_nonneg_left (outer_bound hs v w) (by linarith)
    have t5 : (LC * Md + LC * 0.000002) * (gSemi w * mSemi v) ≤
        (0.32 * 0.03901 + LC * 0.0000034) * (gSemi w * mSemi v) :=
      mul_le_mul_of_nonneg_right hMd (mul_nonneg hgw hmv)
    have n1 := norm_add_le (c₁ * inner ℂ (VK.γ (rotKappa 1) w) (VK.γ (rotKappa 1) v) +
        c₂ * inner ℂ (VK.ι (rotKappa 1) w) (VK.ι (rotKappa 1) v) + (LC : ℂ) * inner ℂ w (D v))
      ((LC : ℂ) * inner ℂ w (To v))
    have n2 := norm_add_le (c₁ * inner ℂ (VK.γ (rotKappa 1) w) (VK.γ (rotKappa 1) v) +
        c₂ * inner ℂ (VK.ι (rotKappa 1) w) (VK.ι (rotKappa 1) v)) ((LC : ℂ) * inner ℂ w (D v))
    have n3 := norm_add_le (c₁ * inner ℂ (VK.γ (rotKappa 1) w) (VK.γ (rotKappa 1) v))
      (c₂ * inner ℂ (VK.ι (rotKappa 1) w) (VK.ι (rotKappa 1) v))
    have e5 : LC * (Md * gSemi w * mSemi v) + LC * (0.000002 * gSemi w * mSemi v) =
        (LC * Md + LC * 0.000002) * (gSemi w * mSemi v) := by ring
    nlinarith [t1, t2, t3, t4, t5, n1, n2, n3, e5]

/-! ## The premise on Ω -/

lemma measurableSet_Ω' : MeasurableSet Ω := by
  have hc : Continuous radius := by unfold radius; fun_prop
  exact measurableSet_lt measurable_const hc.measurable

lemma premise_dx (hP : BaseChangeCertified) :
    ∀ᵐ x ∂dx, ∀ w ∈ closedBall (LC : ℂ) 0.04,
      LC * vnorm (fun k => Base.baseFlowC w x k - Base.baseFlowC (LC : ℂ) x k) ≤ 0.304937 * ‖w - LC‖ :=
  (ae_restrict_iff' measurableSet_Ω').2 hP

lemma vnorm_ofReal_sub (a b : Idx → ℝ) :
    vnorm (fun k => ((a k : ℝ) : ℂ) - ((b k : ℝ) : ℂ)) = Real.sqrt ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := by
  simp only [vnorm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma LC_nonneg : 0 ≤ LC := by obtain ⟨h, -⟩ := LC_gt; linarith

lemma norm_ofReal_sub_LC (x : ℝ) : ‖(x : ℂ) - (LC : ℂ)‖ = |x - LC| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The real base change: |⟨w, (𝒯(e₁+C(x)) − 𝒯(e₁+C(λ_c)))v⟩| ≤ (.304937|x − λ_c|/λ_c)‖γ w‖‖ι v‖. -/
lemma baseChange_real (hP : BaseChangeCertified) {x : ℝ} (hx : |x - LC| ≤ 0.04) (v w : VK.E₁) :
    ‖inner ℂ w ((baseTransport x - baseTransport LC) v)‖ ≤
      (0.304937 * |x - LC| / LC) * gSemi w * mSemi v := by
  obtain ⟨hL1, -⟩ := LC_gt
  have hx0 : 0 ≤ x := by have := (abs_le.1 hx).1; linarith
  set δ := transportField x - transportField LC
  have hm : Measurable δ := (measurable_transportField x).sub (measurable_transportField LC)
  have hB : ∀ y k, |δ y k| ≤ (1 + baseBound x) + (1 + baseBound LC) :=
    fun y k => (abs_sub _ _).trans (add_le_add (transportField_le x y k) (transportField_le LC y k))
  have hM0 : 0 ≤ 0.304937 * |x - LC| / LC := div_nonneg (by positivity) LC_nonneg
  have hae : ∀ᵐ y ∂dx, δ y 0 ^ 2 + δ y 1 ^ 2 ≤ (0.304937 * |x - LC| / LC) ^ 2 := by
    filter_upwards [premise_dx hP, ae_restrict_of_ae (μ := volume) (s := Ω) (baseField_ae_eq x),
      ae_restrict_of_ae (μ := volume) (s := Ω) (baseField_ae_eq LC)] with y hy h1 h2
    have hw : (x : ℂ) ∈ closedBall (LC : ℂ) 0.04 := by
      rw [mem_closedBall, dist_eq_norm, norm_ofReal_sub_LC]; exact hx
    have h := hy _ hw
    rw [baseFlowC_ofReal hx0, baseFlowC_ofReal LC_nonneg, vnorm_ofReal_sub, norm_ofReal_sub_LC] at h
    have hδ : ∀ k, δ y k = baseFlow x y k - baseFlow LC y k := fun k => by
      simp only [δ, Pi.sub_apply, transportField, h1, h2]; ring
    rw [hδ 0, hδ 1]
    have hs : Real.sqrt ((baseFlow x y 0 - baseFlow LC y 0) ^ 2 + (baseFlow x y 1 - baseFlow LC y 1) ^ 2) ≤
        0.304937 * |x - LC| / LC := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [baseTransport_sub, ← transOpAE_eq_transOpOf hm hB]
  exact transOpAE_le_grad_mass hm hM0 hae v w

/-! ## The two theorems -/

/-- **`centreSplit` for the real trial pencil.** -/
theorem centreSplit_real (TA : TrialData.TrialArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) {g φ : Point → Idx → ℝ}
    {x : ℝ} (hx : |x - LC| ≤ 0.03901) (hW : W x = realW g x) (hs : SteadyCmp g φ)
    (hP : BaseChangeCertified) : centreSplit (trialPencil TA W x) centreB := by
  obtain ⟨hL1, hL2⟩ := LC_gt
  have hz : ‖(x : ℂ) - LC‖ ≤ 0.03901 := by rw [norm_ofReal_sub_LC]; exact hx
  refine centreSplit_core hs (trialV TA) (x : ℂ) hz (W x) (baseTransport x - baseTransport LC) ?_
    (baseChange_real hP (hx.trans (by norm_num))) ?_
  · rw [hW, realW]; abel
  · have e : LC * (0.304937 * |x - LC| / LC) = 0.304937 * |x - LC| := by
      field_simp
    rw [e]
    nlinarith [abs_nonneg (x - LC)]

/-- The frozen base change: 𝒯(e₁+C(l)) − 𝒯(e₁+C(λ_c)) + 𝒯_ℂ(C(z) − C(l)) = 𝒯_ℂ(C(z) − C(λ_c)), bounded by
2·(.304937|z − λ_c|/λ_c)‖γ w‖‖ι v‖. -/
lemma baseChange_frozen (hP : BaseChangeCertified) {l : ℝ} {z : ℂ} (hl : |l - LC| ≤ 0.04)
    (hz : ‖z - LC‖ ≤ 0.04) (v w : VK.E₁) :
    ‖inner ℂ w ((baseTransport l - baseTransport LC +
        transOpCAE (fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k)) v)‖ ≤
      2 * (0.304937 * ‖z - LC‖ / LC) * gSemi w * mSemi v := by
  obtain ⟨hL1, -⟩ := LC_gt
  have hl0 : 0 ≤ l := by have := (abs_le.1 hl).1; linarith
  set Δ : Point → Idx → ℂ := fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k
  set Δ' : Point → Idx → ℂ := fun x k => Base.baseFlowC z x k - Base.baseFlowC (LC : ℂ) x k
  have hmC : ∀ (w : ℂ) (k : Idx), Measurable fun x => Base.baseFlowC w x k := fun w k =>
    (measurable_pi_apply k).comp (measurable_baseFlowC w)
  have hΔ : Measurable Δ := measurable_pi_lambda _ fun k => (hmC z k).sub (hmC _ k)
  have hΔ' : Measurable Δ' := measurable_pi_lambda _ fun k => (hmC z k).sub (hmC _ k)
  have hzb : z ∈ closedBall (LC : ℂ) 0.04 := by rw [mem_closedBall, dist_eq_norm]; exact hz
  have hlb : (l : ℂ) ∈ closedBall (LC : ℂ) 0.04 := by
    rw [mem_closedBall, dist_eq_norm, norm_ofReal_sub_LC]; exact hl
  -- the imaginary parts agree
  have him : (fun x k => (Δ x k).im) = (fun x k => (Δ' x k).im) := by
    funext x k
    simp only [Δ, Δ', baseFlowC_ofReal hl0, baseFlowC_ofReal LC_nonneg, Complex.sub_im, Complex.ofReal_im]
  -- vnorm ≤ 1 a.e. for the differences from the centre
  have hv1 : ∀ᵐ x ∂dx, ∀ w ∈ closedBall (LC : ℂ) 0.04,
      vnorm (fun k => Base.baseFlowC w x k - Base.baseFlowC (LC : ℂ) x k) ≤ 1 := by
    filter_upwards [premise_dx hP] with x hx w hw
    have h := hx w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have : LC * vnorm (fun k => Base.baseFlowC w x k - Base.baseFlowC (LC : ℂ) x k) ≤ LC * 1 := by
      nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hre_m : Measurable (fun x k => (Δ x k).re) :=
    measurable_pi_lambda _ fun k => Complex.measurable_re.comp ((measurable_pi_apply k).comp hΔ)
  have hre_m' : Measurable (fun x k => (Δ' x k).re) :=
    measurable_pi_lambda _ fun k => Complex.measurable_re.comp ((measurable_pi_apply k).comp hΔ')
  have hreB : ∀ᵐ x ∂dx, ∀ k, |(Δ x k).re| ≤ 2 := by
    filter_upwards [hv1] with x hx k
    have a := (norm_le_vnorm _ k).trans (hx z hzb)
    have b := (norm_le_vnorm _ k).trans (hx _ hlb)
    beta_reduce at a b
    have e : Δ x k = (Base.baseFlowC z x k - Base.baseFlowC (LC : ℂ) x k) -
        (Base.baseFlowC (l : ℂ) x k - Base.baseFlowC (LC : ℂ) x k) := by simp only [Δ]; ring
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [e]; refine (norm_sub_le _ _).trans ?_; linarith
  set δ := transportField l - transportField LC
  have hδm : Measurable δ := (measurable_transportField l).sub (measurable_transportField LC)
  have hδB : ∀ y k, |δ y k| ≤ (1 + baseBound l) + (1 + baseBound LC) :=
    fun y k => (abs_sub _ _).trans (add_le_add (transportField_le l y k) (transportField_le LC y k))
  have hsum : transOpAE δ + transOpAE (fun x k => (Δ x k).re) = transOpAE (fun x k => (Δ' x k).re) := by
    refine transOpAE_add_ae hδm hre_m hre_m' (Filter.Eventually.of_forall fun y => hδB y) hreB ?_
    filter_upwards [ae_restrict_of_ae (μ := volume) (s := Ω) (baseField_ae_eq l),
      ae_restrict_of_ae (μ := volume) (s := Ω) (baseField_ae_eq LC)] with y h1 h2 k
    simp only [Δ, Δ', δ, Pi.sub_apply, transportField, h1, h2, baseFlowC_ofReal hl0,
      baseFlowC_ofReal LC_nonneg, Complex.sub_re, Complex.ofReal_re]
    ring
  have hop : baseTransport l - baseTransport LC + transOpCAE Δ = transOpCAE Δ' := by
    rw [baseTransport_sub, ← transOpAE_eq_transOpOf hδm hδB, transOpCAE, transOpCAE, him, ← hsum]
    abel
  have hM0 : 0 ≤ 0.304937 * ‖z - LC‖ / LC := div_nonneg (by positivity) LC_nonneg
  have hM : ∀ᵐ x ∂dx, vnorm (Δ' x) ≤ 0.304937 * ‖z - LC‖ / LC := by
    filter_upwards [premise_dx hP] with x hx
    have h := hx z hzb
    rw [le_div_iff₀ (by linarith)]; linarith
  rw [hop]
  exact transOpCAE_le_grad_mass hΔ' hM0 hM v w

/-- **`centreSplit` for the frozen trial pencil.** -/
theorem centreSplit_frozen (TA : TrialData.TrialArchive) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    {g φ : Point → Idx → ℝ} {l : ℝ} {z : ℂ} (hl : |l - LC| ≤ 0.005) (hzl : ‖z - l‖ ≤ 0.0141)
    (hWf : Wf l z = frozenWae g l z) (hs : SteadyCmp g φ) (hP : BaseChangeCertified) :
    centreSplit (trialFrozen TA Wf l z) centreB := by
  obtain ⟨hL1, hL2⟩ := LC_gt
  have hz : ‖z - LC‖ ≤ 0.0191 := by
    have e : z - LC = (z - l) + ((l : ℂ) - LC) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_ofReal_sub_LC]; linarith
  refine centreSplit_core hs (trialV TA) z (hz.trans (by norm_num)) (Wf l z)
    (baseTransport l - baseTransport LC +
      transOpCAE (fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k)) ?_
    (baseChange_frozen hP (hl.trans (by norm_num)) (hz.trans (by norm_num))) ?_
  · rw [hWf, frozenWae, realW]; abel
  · have e : LC * (2 * (0.304937 * ‖z - LC‖ / LC)) = 2 * 0.304937 * ‖z - LC‖ := by
      field_simp
    rw [e]
    nlinarith [norm_nonneg (z - LC)]

end Karman.Wake

#print axioms Karman.Wake.VK.transOp_le_grad_mass
#print axioms Karman.Wake.centreSplit_core
#print axioms Karman.Wake.centreSplit_real
#print axioms Karman.Wake.centreSplit_frozen
