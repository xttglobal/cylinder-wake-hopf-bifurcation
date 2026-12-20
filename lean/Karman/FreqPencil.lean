import Karman.CentreSplit
import Karman.JetRoot

/-! # The frequency-k pencil and the comparison clause of `low`

Spec `notes/lean/low-compare-spec.md` (component 1 of `notes/lean/low-rotated-plan.md`). For 2 ≤ k ≤ 11 the
frequency-k space is `HSK k = V_κ` with κ = κ_k = `rotKappa k`; the pencil and the centre operator are

  `UKz z g k l = (λ_c/l)𝒦 + ((λ_c/l)·k·z(l))𝒩 + λ_c(𝒯(e₁ + C(l)) + 𝒯(g l))`,
  `centreK k  = 𝒦 + i(8.5561k)𝒩 + λ_c𝒯(e₁ + C(λ_c))`,

(𝒦 = `gradOp`, 𝒩 = `massOp`, 𝒯 the transport operator on V_κ). With Re z(l) = 0,

  `UKz − centreK = (λ_c/l − 1)𝒦 + i(k(λ_c/l)Im z − 8.5561k)𝒩 + λ_c[𝒯(e₁+C(l)) − 𝒯(e₁+C(λ_c))]
                    + λ_c𝒯(1_{r<1600}φ) + λ_c𝒯(1_{r≥1600}φ)`,

and the five terms give the comparison clause of `low` (Main.lean l. 330–333): the gradient term exactly, the mass
term exactly, the base change by `BaseChangeCertified` (.304937 ≤ .32), the inner correction through L⁴ with
66.5·(8κ_k)^{-1/4} ≤ 66.5·(8κ_2)^{-1/4} ≤ 64.75 (`cL4_kapK_le`), the outer correction pointwise 2·10⁻⁶.

The k = 1 lemmas of `CentreSplit.lean` (which fix κ = `rotKappa 1` through `transOpOf`, `transOpAE`, `gSemi`,
`mSemi`) are copied here generalised in κ; the originals are not edited.
-/

noncomputable section
namespace Karman.Wake
namespace Freq
open MeasureTheory Metric Filter UniformSpace VK

/-! ## The weight κ_k and the space -/

/-- κ_k = `rotKappa k` for 1 ≤ k ≤ 12, and 1 otherwise (any positive value). -/
def kapK (k : ℕ) : ℝ := if 1 ≤ k ∧ k ≤ 12 then rotKappa k else 1

lemma rotKappa_pos {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 12) : 0 < rotKappa k := by
  interval_cases k <;> norm_num [rotKappa]

lemma kapK_pos (k : ℕ) : 0 < kapK k := by
  unfold kapK
  split_ifs with h
  · exact rotKappa_pos h.1 h.2
  · exact one_pos

instance fact_kapK (k : ℕ) : Fact (0 < kapK k) := ⟨kapK_pos k⟩

lemma kapK_eq {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 12) : kapK k = rotKappa k := by
  rw [kapK, if_pos ⟨h1, h2⟩]

/-- The frequency-k space V_{κ_k}. -/
abbrev HSK (k : ℕ) : Type := Vκ (kapK k)

/-! ## Transport on V_κ for any κ -/

section Generic
variable (κ : ℝ) [Fact (0 < κ)]

open Classical in
/-- 𝒯 b on V_κ if b is measurable and bounded, else 0. -/
def transOpOfK (b : Point → Idx → ℝ) : Vκ κ →L[ℂ] Vκ κ :=
  if h : Measurable b ∧ ∃ B : ℝ, ∀ x k, |b x k| ≤ B then
    VK.transOp κ b h.1 h.2.choose h.2.choose_spec
  else 0

theorem transOpOfK_eq {b : Point → Idx → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ x k, |b x k| ≤ B) :
    transOpOfK κ b = VK.transOp κ b hb B hB := by
  have h : Measurable b ∧ ∃ B : ℝ, ∀ x k, |b x k| ≤ B := ⟨hb, B, hB⟩
  rw [transOpOfK, dif_pos h]
  exact VK.transOp_congr_ae _ _ _ _ _ (Filter.EventuallyEq.refl _ _)

theorem transOpOfK_add {b₁ b₂ : Point → Idx → ℝ} (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    {B₁ B₂ : ℝ} (hB₁ : ∀ x k, |b₁ x k| ≤ B₁) (hB₂ : ∀ x k, |b₂ x k| ≤ B₂) :
    transOpOfK κ (b₁ + b₂) = transOpOfK κ b₁ + transOpOfK κ b₂ := by
  have hB : ∀ x k, |(b₁ + b₂) x k| ≤ B₁ + B₂ := fun x k =>
    (abs_add_le _ _).trans (add_le_add (hB₁ x k) (hB₂ x k))
  rw [transOpOfK_eq κ (hb₁.add hb₂) hB, transOpOfK_eq κ hb₁ hB₁, transOpOfK_eq κ hb₂ hB₂]
  exact VK.transOp_add _ hb₁ hb₂ hB₁ hB₂ _ hB

/-- The base transport block 𝒯(e₁ + C_l) on V_κ. -/
def baseTransportK (l : ℝ) : Vκ κ →L[ℂ] Vκ κ :=
  VK.transOp κ (transportField l) (measurable_transportField l) (1 + baseBound l) (transportField_le l)

/-- **Transport pairing against ‖∇w‖ and ‖v‖₂ on V_κ.** If |b|₂ ≤ M pointwise,
|⟨w, 𝒯(b)v⟩| ≤ M‖γ w‖‖ι v‖. -/
theorem transOpK_le_grad_mass (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, b x 0 ^ 2 + b x 1 ^ 2 ≤ M ^ 2) (v z : Vκ κ) :
    ‖inner ℂ z (VK.transOp κ b hb B hB v)‖ ≤ M * ‖γ κ z‖ * ‖ι κ v‖ := by
  have hcl : IsClosed {p : Completion (TestSol κ) × Completion (TestSol κ) |
      ‖inner ℂ (p.2 : Vκ κ) (VK.transOp κ b hb B hB p.1)‖ ≤ M * ‖γ κ p.2‖ * ‖ι κ p.1‖} := by
    refine isClosed_le ?_ ?_
    · exact (continuous_snd.inner ((VK.transOp κ b hb B hB).continuous.comp continuous_fst)).norm
    · exact (continuous_const.mul ((γ κ).continuous.comp continuous_snd).norm).mul
        ((ι κ).continuous.comp continuous_fst).norm
  refine Completion.induction_on₂ (p := fun v z : Completion (TestSol κ) =>
    ‖inner ℂ (z : Vκ κ) (VK.transOp κ b hb B hB v)‖ ≤ M * ‖γ κ z‖ * ‖ι κ v‖) v z hcl fun u w => ?_
  change ‖inner ℂ (toVκ κ w) (VK.transOp κ b hb B hB (toVκ κ u))‖ ≤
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

/-- The a.e. form: if |b|₂ ≤ M dx-a.e., |⟨w, 𝒯(b)v⟩| ≤ M‖γ w‖‖ι v‖. -/
theorem transOpK_le_grad_mass_ae (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ)
    (hB : ∀ x k, |b x k| ≤ B) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᵐ x ∂dx, b x 0 ^ 2 + b x 1 ^ 2 ≤ M ^ 2)
    (v z : Vκ κ) :
    ‖inner ℂ z (VK.transOp κ b hb B hB v)‖ ≤ M * ‖γ κ z‖ * ‖ι κ v‖ := by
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
  have hae : b =ᵐ[dx] S.indicator b := by
    filter_upwards [hM] with x hx
    rw [Set.indicator_of_mem (show x ∈ S from hx)]
  rw [VK.transOp_congr_ae κ hb hm0 hB hbd hae]
  exact transOpK_le_grad_mass κ _ hm0 M hbd hM0 hpt v z

/-- The steady correction splits as 𝒯(1_{r<1600}φ) + 𝒯(1_{r≥1600}φ) on V_κ. -/
lemma steadyK_split {g φ : Point → Idx → ℝ} (hs : SteadyCmp g φ) :
    ∃ (hi : Measurable (innerSet.indicator φ)) (ho : Measurable (innerSetᶜ.indicator φ)) (B : ℝ)
      (hBi : ∀ x k, |innerSet.indicator φ x k| ≤ B) (hBo : ∀ x k, |innerSetᶜ.indicator φ x k| ≤ B),
      transOpOfK κ g = VK.transOp κ _ hi B hBi + VK.transOp κ _ ho B hBo := by
  obtain ⟨B, hB⟩ := hs.bdd
  obtain ⟨Bg, hBg⟩ := hs.bdd_g
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hi := hs.meas.indicator measurableSet_innerSet
  have ho := hs.meas.indicator measurableSet_innerSet.compl
  have bnd : ∀ S : Set Point, ∀ x k, |S.indicator φ x k| ≤ B := fun S x k => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hB x k
    · rw [Set.indicator_of_notMem hx]; simpa using hB0
  have hsum : Measurable (innerSet.indicator φ + innerSetᶜ.indicator φ) := hi.add ho
  have hBs : ∀ x k, |(innerSet.indicator φ + innerSetᶜ.indicator φ) x k| ≤ B := by
    rw [Set.indicator_self_add_compl]; exact hB
  refine ⟨hi, ho, B, bnd _, bnd _, ?_⟩
  rw [transOpOfK_eq κ hs.meas_g hBg, ← VK.transOp_add κ hi ho (bnd _) (bnd _) hsum hBs]
  refine VK.transOp_congr_ae κ _ _ _ _ ?_
  rw [Set.indicator_self_add_compl]
  exact hs.ae.symm

/-- Inner correction through L⁴: |⟨w, 𝒯(1_{r<1600}φ)v⟩| ≤ 66.5·2·10⁻⁷·(8κ)^{-1/4}‖w‖‖v‖. -/
lemma innerK_bound {g φ : Point → Idx → ℝ} (hs : SteadyCmp g φ) (hi : Measurable (innerSet.indicator φ))
    {B : ℝ} (hB : ∀ x k, |innerSet.indicator φ x k| ≤ B) (v w : Vκ κ) :
    ‖inner ℂ w (VK.transOp κ _ hi B hB v)‖ ≤ (66.5 * 0.0000002) * L4.cL4 κ * ‖w‖ * ‖v‖ := by
  obtain ⟨K, hK⟩ := hs.lip
  obtain ⟨hI, h4⟩ := inner_L4_of_c4 hK hs.wall hs.energy
  exact Move.Sym.transOp_le_L4 κ _ hi B hB (A := 66.5 * 0.0000002) (by norm_num) hI h4 v w

/-- Outer correction, pointwise 2·10⁻⁶: |⟨w, 𝒯(1_{r≥1600}φ)v⟩| ≤ 2·10⁻⁶‖γ w‖‖ι v‖. -/
lemma outerK_bound {g φ : Point → Idx → ℝ} (hs : SteadyCmp g φ) (ho : Measurable (innerSetᶜ.indicator φ))
    {B : ℝ} (hB : ∀ x k, |innerSetᶜ.indicator φ x k| ≤ B) (v w : Vκ κ) :
    ‖inner ℂ w (VK.transOp κ _ ho B hB v)‖ ≤ 0.000002 * ‖γ κ w‖ * ‖ι κ v‖ := by
  have hpt : ∀ x, innerSetᶜ.indicator φ x 0 ^ 2 + innerSetᶜ.indicator φ x 1 ^ 2 ≤ 0.000002 ^ 2 := fun x => by
    by_cases hx : x ∈ innerSetᶜ
    · rw [Set.indicator_of_mem hx]; exact hs.outer x hx
    · rw [Set.indicator_of_notMem hx]; norm_num
  exact transOpK_le_grad_mass κ _ ho B hB (by norm_num) hpt v w

/-- 𝒯(e₁ + C(a)) − 𝒯(e₁ + C(b)) = 𝒯(transportField a − transportField b) on V_κ. -/
lemma baseTransportK_sub (a b : ℝ) :
    baseTransportK κ a - baseTransportK κ b = VK.transOp κ (transportField a - transportField b)
      ((measurable_transportField a).sub (measurable_transportField b)) ((1 + baseBound a) + (1 + baseBound b))
      (fun x k => (abs_sub _ _).trans (add_le_add (transportField_le a x k) (transportField_le b x k))) := by
  have hm := (measurable_transportField a).sub (measurable_transportField b)
  have hB : ∀ x k, |(transportField a - transportField b) x k| ≤ (1 + baseBound a) + (1 + baseBound b) :=
    fun x k => (abs_sub _ _).trans (add_le_add (transportField_le a x k) (transportField_le b x k))
  have e : transportField b + (transportField a - transportField b) = transportField a := by abel
  have hms : Measurable (transportField b + (transportField a - transportField b)) :=
    (measurable_transportField b).add hm
  have hBs : ∀ x k, |(transportField b + (transportField a - transportField b)) x k| ≤ 1 + baseBound a := by
    rw [e]; exact transportField_le a
  have h := VK.transOp_add κ (measurable_transportField b) hm (transportField_le b) hB hms hBs
  have h2 : VK.transOp κ _ hms _ hBs = baseTransportK κ a :=
    VK.transOp_congr_ae κ _ _ _ _ (by rw [e])
  have h3 : baseTransportK κ a = baseTransportK κ b + VK.transOp κ _ hm _ hB := h2.symm.trans h
  rw [h3]; abel

/-- The real base change on V_κ: |⟨w, (𝒯(e₁+C(x)) − 𝒯(e₁+C(λ_c)))v⟩| ≤ (.304937|x − λ_c|/λ_c)‖γ w‖‖ι v‖. -/
lemma baseChangeK (hP : BaseChangeCertified) {x : ℝ} (hx : |x - LC| ≤ 0.04) (v w : Vκ κ) :
    ‖inner ℂ w ((baseTransportK κ x - baseTransportK κ LC) v)‖ ≤
      (0.304937 * |x - LC| / LC) * ‖γ κ w‖ * ‖ι κ v‖ := by
  obtain ⟨hL1, -⟩ := LC_gt
  have hx0 : 0 ≤ x := by have := (abs_le.1 hx).1; linarith
  have hM0 : 0 ≤ 0.304937 * |x - LC| / LC := div_nonneg (by positivity) LC_nonneg
  have hae : ∀ᵐ y ∂dx, (transportField x - transportField LC) y 0 ^ 2 +
      (transportField x - transportField LC) y 1 ^ 2 ≤ (0.304937 * |x - LC| / LC) ^ 2 := by
    filter_upwards [premise_dx hP, ae_restrict_of_ae (μ := volume) (s := Ω) (baseField_ae_eq x),
      ae_restrict_of_ae (μ := volume) (s := Ω) (baseField_ae_eq LC)] with y hy h1 h2
    have hw : (x : ℂ) ∈ closedBall (LC : ℂ) 0.04 := by
      rw [mem_closedBall, dist_eq_norm, norm_ofReal_sub_LC]; exact hx
    have h := hy _ hw
    rw [baseFlowC_ofReal hx0, baseFlowC_ofReal LC_nonneg, vnorm_ofReal_sub, norm_ofReal_sub_LC] at h
    have hδ : ∀ k, (transportField x - transportField LC) y k = baseFlow x y k - baseFlow LC y k :=
      fun k => by simp only [Pi.sub_apply, transportField, h1, h2]; ring
    rw [hδ 0, hδ 1]
    have hs : Real.sqrt ((baseFlow x y 0 - baseFlow LC y 0) ^ 2 + (baseFlow x y 1 - baseFlow LC y 1) ^ 2) ≤
        0.304937 * |x - LC| / LC := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [baseTransportK_sub]
  exact transOpK_le_grad_mass_ae κ _ _ _ _ hM0 hae v w

end Generic

/-! ## Numerical constants for 2 ≤ k ≤ 11 -/

lemma rotKappa_two_le {k : ℕ} (h2 : 2 ≤ k) (h11 : k ≤ 11) : rotKappa 2 ≤ kapK k := by
  rw [kapK_eq (by omega) (by omega)]
  interval_cases k <;> norm_num [rotKappa]

/-- 66.5·(8κ_k)^{-1/4} ≤ 66.5·(8κ_2)^{-1/4} ≤ 64.75 (the latter ≈ 64.688). -/
lemma cL4_kapK_le {k : ℕ} (h2 : 2 ≤ k) (h11 : k ≤ 11) : 66.5 * L4.cL4 (kapK k) ≤ 64.75 := by
  have hc : L4.cL4 (kapK k) ^ 4 = (8 * kapK k)⁻¹ := L4.cL4_pow (kapK k)
  have h0 : 0 ≤ L4.cL4 (kapK k) := L4.cL4_nonneg (kapK k)
  have hk2 := rotKappa_two_le h2 h11
  have hpos : 0 < 8 * rotKappa 2 := by norm_num [rotKappa]
  have h4 : (66.5 * L4.cL4 (kapK k)) ^ 4 ≤ (64.75 : ℝ) ^ 4 := by
    rw [mul_pow, hc]
    calc (66.5 : ℝ) ^ 4 * (8 * kapK k)⁻¹ ≤ 66.5 ^ 4 * (8 * rotKappa 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hpos (by linarith)) (by norm_num)
      _ ≤ 64.75 ^ 4 := by norm_num [rotKappa]
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h4

/-- 0.1868·k ≤ √κ_k for 2 ≤ k ≤ 11 (tightest at k = 11). -/
lemma r_kapK_le {k : ℕ} (h2 : 2 ≤ k) (h11 : k ≤ 11) : 0.1868 * (k : ℝ) ≤ Real.sqrt (kapK k) := by
  rw [kapK_eq (by omega) (by omega)]
  apply Real.le_sqrt_of_sq_le
  interval_cases k <;> norm_num [rotKappa]

/-! ## The frequency-k operators -/

/-- The gradient seminorm on `HSK k`. -/
abbrev gK (k : ℕ) (v : HSK k) : ℝ := ‖γ (kapK k) v‖
/-- The mass seminorm on `HSK k`. -/
abbrev mK (k : ℕ) (v : HSK k) : ℝ := ‖ι (kapK k) v‖
/-- The scale r = √κ_k. -/
abbrev rK (k : ℕ) : ℝ := Real.sqrt (kapK k)
/-- The centre frequency ω_k = 8.5561·k. -/
abbrev omK (k : ℕ) : ℝ := 8.5561 * (k : ℝ)

/-- The frequency-k pencil, (λ_c/l)(𝒦 + kz𝒩 + l·W_k(l)), for a scalar path z and steady corrections g. -/
def UKz (z : ℝ → ℂ) (g : ℝ → Point → Idx → ℝ) (k : ℕ) (l : ℝ) : HSK k →L[ℂ] HSK k :=
  ((LC / l : ℝ) : ℂ) • gradOp (kapK k) + (((LC / l : ℝ) : ℂ) * k * z l) • massOp (kapK k) +
    (LC : ℂ) • (baseTransportK (kapK k) l + transOpOfK (kapK k) (g l))

/-- The frequency-k pencil with z_l = `tracked (movingScalar (trialPencil TA W)) l`. -/
def UK (TA : TrialData.TrialArchive) (W : ℝ → E₁ →L[ℂ] E₁) (g : ℝ → Point → Idx → ℝ) (k : ℕ) (l : ℝ) :
    HSK k →L[ℂ] HSK k :=
  UKz (fun l => tracked (movingScalar (trialPencil TA W)) l) g k l

/-- The frequency-k centre operator 𝒦 + i(8.5561k)𝒩 + λ_c𝒯(e₁ + C(λ_c)). -/
def centreK (k : ℕ) : HSK k →L[ℂ] HSK k :=
  gradOp (kapK k) + (((8.5561 * k : ℝ) : ℂ) * Complex.I) • massOp (kapK k) +
    (LC : ℂ) • baseTransportK (kapK k) LC

/-! ## The comparison -/

lemma norm_coef_grad {l : ℝ} (hl : 0 < l) : ‖((LC / l : ℝ) : ℂ) - 1‖ = |l - LC| / l := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have e : LC / l - 1 = -(l - LC) / l := by field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos hl]

lemma norm_coef_mass {l : ℝ} {k : ℕ} {z : ℂ} (hz : z.re = 0) :
    ‖((LC / l : ℝ) : ℂ) * k * z - ((8.5561 * k : ℝ) : ℂ) * Complex.I‖ =
      |(k : ℝ) * (LC / l * z.im) - 8.5561 * k| := by
  have e : ((LC / l : ℝ) : ℂ) * k * z - ((8.5561 * k : ℝ) : ℂ) * Complex.I =
      (((k : ℝ) * (LC / l * z.im) - 8.5561 * k : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hz]
    · simp [hz]; ring
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **The comparison clause of `low` at frequency k** (Main.lean l. 330–333), for the concrete pencil
`UKz z g k l` and centre `centreK k`, 2 ≤ k ≤ 11, l in the crossing interval, Re z(l) = 0. -/
theorem low_compare (z : ℝ → ℂ) (g : ℝ → Point → Idx → ℝ) {φ : Point → Idx → ℝ} {l : ℝ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hs : SteadyCmp (g l) φ) (hP : BaseChangeCertified)
    (hz : (z l).re = 0) {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 12) (x y : HSK k) :
    ‖inner ℂ y ((UKz z g k l - centreK k) x)‖ ≤
      |l - LC| / l * gK k x * gK k y + LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ +
      (0.32 * |l - LC| + LC * 0.000002) * mK k x * gK k y +
        |(k : ℝ) * (LC / l * (z l).im) - omK k| * mK k x * mK k y := by
  simp only [gK, mK, omK]
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨hL1, hL2⟩ := LC_gt
  have hlpos : 0 < l := by linarith
  have hlc : |l - LC| ≤ 0.04 := abs_le.2 ⟨by linarith, by linarith⟩
  have hLn : ‖(LC : ℂ)‖ = LC := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  obtain ⟨hi, ho, B, hBi, hBo, hsplit⟩ := steadyK_split (kapK k) hs
  have hdiff : UKz z g k l - centreK k =
      (((LC / l : ℝ) : ℂ) - 1) • gradOp (kapK k) +
      (((LC / l : ℝ) : ℂ) * k * z l - ((8.5561 * k : ℝ) : ℂ) * Complex.I) • massOp (kapK k) +
      (LC : ℂ) • (baseTransportK (kapK k) l - baseTransportK (kapK k) LC) +
      (LC : ℂ) • VK.transOp (kapK k) _ hi B hBi + (LC : ℂ) • VK.transOp (kapK k) _ ho B hBo := by
    rw [UKz, centreK, hsplit]
    module
  have hexp : inner ℂ y ((UKz z g k l - centreK k) x) =
      (((LC / l : ℝ) : ℂ) - 1) * inner ℂ (γ (kapK k) y) (γ (kapK k) x) +
      (((LC / l : ℝ) : ℂ) * k * z l - ((8.5561 * k : ℝ) : ℂ) * Complex.I) *
        inner ℂ (ι (kapK k) y) (ι (kapK k) x) +
      (LC : ℂ) * inner ℂ y ((baseTransportK (kapK k) l - baseTransportK (kapK k) LC) x) +
      (LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ hi B hBi x) +
      (LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ ho B hBo x) := by
    rw [hdiff]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
      inner_smul_right, VK.inner_gradOp, VK.inner_massOp]
  rw [hexp]
  have hgx := norm_nonneg (γ (kapK k) x)
  have hgy := norm_nonneg (γ (kapK k) y)
  have hmx := norm_nonneg (ι (kapK k) x)
  have hmy := norm_nonneg (ι (kapK k) y)
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have ha := abs_nonneg (l - LC)
  have t1 : ‖(((LC / l : ℝ) : ℂ) - 1) * inner ℂ (γ (kapK k) y) (γ (kapK k) x)‖ ≤
      |l - LC| / l * ‖γ (kapK k) x‖ * ‖γ (kapK k) y‖ := by
    rw [norm_mul, norm_coef_grad hlpos]
    calc |l - LC| / l * ‖inner ℂ (γ (kapK k) y) (γ (kapK k) x)‖
        ≤ |l - LC| / l * (‖γ (kapK k) y‖ * ‖γ (kapK k) x‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (div_nonneg ha hlpos.le)
      _ = |l - LC| / l * ‖γ (kapK k) x‖ * ‖γ (kapK k) y‖ := by ring
  have t2 : ‖(((LC / l : ℝ) : ℂ) * k * z l - ((8.5561 * k : ℝ) : ℂ) * Complex.I) *
        inner ℂ (ι (kapK k) y) (ι (kapK k) x)‖ ≤
      |(k : ℝ) * (LC / l * (z l).im) - 8.5561 * k| * ‖ι (kapK k) x‖ * ‖ι (kapK k) y‖ := by
    rw [norm_mul, norm_coef_mass hz]
    calc |(k : ℝ) * (LC / l * (z l).im) - 8.5561 * k| * ‖inner ℂ (ι (kapK k) y) (ι (kapK k) x)‖
        ≤ |(k : ℝ) * (LC / l * (z l).im) - 8.5561 * k| * (‖ι (kapK k) y‖ * ‖ι (kapK k) x‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
      _ = _ := by ring
  have t3 : ‖(LC : ℂ) * inner ℂ y ((baseTransportK (kapK k) l - baseTransportK (kapK k) LC) x)‖ ≤
      0.32 * |l - LC| * ‖ι (kapK k) x‖ * ‖γ (kapK k) y‖ := by
    rw [norm_mul, hLn]
    have a := baseChangeK (kapK k) hP hlc x y
    have hLC0 : LC ≠ 0 := by linarith
    calc LC * ‖inner ℂ y ((baseTransportK (kapK k) l - baseTransportK (kapK k) LC) x)‖
        ≤ LC * (0.304937 * |l - LC| / LC * ‖γ (kapK k) y‖ * ‖ι (kapK k) x‖) :=
          mul_le_mul_of_nonneg_left a LC_nonneg
      _ = 0.304937 * |l - LC| * (‖ι (kapK k) x‖ * ‖γ (kapK k) y‖) := by
          field_simp
      _ ≤ 0.32 * |l - LC| * (‖ι (kapK k) x‖ * ‖γ (kapK k) y‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hmx hgy)
      _ = _ := by ring
  have t4 : ‖(LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ hi B hBi x)‖ ≤
      LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ := by
    rw [norm_mul, hLn]
    have a := innerK_bound (kapK k) hs hi hBi x y
    have hc := cL4_kapK_le hk2 (by omega)
    have hc0 := L4.cL4_nonneg (kapK k)
    calc LC * ‖inner ℂ y (VK.transOp (kapK k) _ hi B hBi x)‖
        ≤ LC * ((66.5 * 0.0000002) * L4.cL4 (kapK k) * ‖y‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left a LC_nonneg
      _ = LC * 0.0000002 * (66.5 * L4.cL4 (kapK k)) * (‖x‖ * ‖y‖) := by ring
      _ ≤ LC * 0.0000002 * 64.75 * (‖x‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc (mul_nonneg LC_nonneg (by norm_num))) (mul_nonneg hx hy)
      _ = _ := by ring
  have t5 : ‖(LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ ho B hBo x)‖ ≤
      LC * 0.000002 * ‖ι (kapK k) x‖ * ‖γ (kapK k) y‖ := by
    rw [norm_mul, hLn]
    have a := outerK_bound (kapK k) hs ho hBo x y
    calc LC * ‖inner ℂ y (VK.transOp (kapK k) _ ho B hBo x)‖
        ≤ LC * (0.000002 * ‖γ (kapK k) y‖ * ‖ι (kapK k) x‖) := mul_le_mul_of_nonneg_left a LC_nonneg
      _ = _ := by ring
  set a₁ := (((LC / l : ℝ) : ℂ) - 1) * inner ℂ (γ (kapK k) y) (γ (kapK k) x)
  set a₂ := (((LC / l : ℝ) : ℂ) * k * z l - ((8.5561 * k : ℝ) : ℂ) * Complex.I) *
    inner ℂ (ι (kapK k) y) (ι (kapK k) x)
  set a₃ := (LC : ℂ) * inner ℂ y ((baseTransportK (kapK k) l - baseTransportK (kapK k) LC) x)
  set a₄ := (LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ hi B hBi x)
  set a₅ := (LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ ho B hBo x)
  have n1 := norm_add_le (a₁ + a₂ + a₃ + a₄) a₅
  have n2 := norm_add_le (a₁ + a₂ + a₃) a₄
  have n3 := norm_add_le (a₁ + a₂) a₃
  have n4 := norm_add_le a₁ a₂
  linarith [t1, t2, t3, t4, t5]

/-- The side clauses of `low` for g = ‖γ ·‖, m = ‖ι ·‖, r = √κ_k, ω = 8.5561k. -/
theorem low_side {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 12) :
    0.1868 * (k : ℝ) ≤ rK k ∧ |(k : ℝ) * 8.5561 - omK k| ≤ 0.000001 * k ∧
    (∀ v : HSK k, gK k v ≤ ‖v‖) ∧ (∀ v : HSK k, mK k v ≤ ‖v‖ / rK k) ∧
    (∀ v : HSK k, 0 ≤ gK k v) ∧ (∀ v : HSK k, 0 ≤ mK k v) := by
  refine ⟨r_kapK_le hk2 (by omega), ?_, fun v => norm_γ_le _ v, fun v => norm_ι_le _ v,
    fun v => norm_nonneg _, fun v => norm_nonneg _⟩
  have e : (k : ℝ) * 8.5561 - omK k = 0 := by simp only [omK]; ring
  rw [e, abs_zero]
  positivity

/-- **Component 1 of `low`, packaged as in Main.lean** (the clauses on r, ω, g, m and the comparison clause), for
B = `centreK k`. -/
theorem low_compare_exists (z : ℝ → ℂ) (gs : ℝ → Point → Idx → ℝ) {φ : Point → Idx → ℝ} {l : ℝ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hs : SteadyCmp (gs l) φ) (hP : BaseChangeCertified)
    (hz : (z l).re = 0) {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 12) :
    ∃ (B : HSK k →L[ℂ] HSK k) (g m : HSK k → ℝ) (r ω : ℝ),
      0.1868 * k ≤ r ∧ |(k : ℝ) * 8.5561 - ω| ≤ 0.000001 * k ∧
      (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / r) ∧ (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧
      (∀ x y, ‖inner ℂ y ((UKz z gs k l - B) x)‖ ≤
        |l - LC| / l * g x * g y + LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ +
        (0.32 * |l - LC| + LC * 0.000002) * m x * g y +
          |(k : ℝ) * (LC / l * (z l).im) - ω| * m x * m y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := low_side hk2 hk
  exact ⟨centreK k, gK k, mK k, rK k, omK k, h1, h2, h3, h4, h5, h6,
    fun x y => low_compare z gs hl hs hP hz hk2 hk x y⟩

end Freq
end Karman.Wake

#print axioms Karman.Wake.Freq.transOpK_le_grad_mass
#print axioms Karman.Wake.Freq.low_compare
#print axioms Karman.Wake.Freq.low_compare_exists
