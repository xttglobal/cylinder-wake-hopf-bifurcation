import Karman.MassMap

/-! # The gradient map of V_κ into L²(Ω; ℂ^{2×2}) and the operator 𝒦 = I − κ𝒩

`Grad` is L²(Ω; ℂ^{Idx×Idx}) for `dx`. `γ₀ κ u` is the class of x ↦ (∂_i u_k(x))_{(i,k)}, with
‖γ₀ u‖ ≤ ‖u‖ (the gradient part of ‖u‖² is at most the whole); `γ κ` is its extension to `V_κ`, and
`gradOp κ = (γ κ)† ∘ γ κ`. On V_κ, `gradOp κ + κ • massOp κ = id` (`gradOp_add_massOp`), proved on
trial fields from `form = gradient part + κ · mass part` and extended by density.

For b measurable with |b_i(x)| ≤ B: `β₀ κ b hb B hB` is v ↦ [(b_i v_k + v_i b_k)_{(i,k)}] with
‖β₀ v‖ ≤ √(8B²/κ)·‖v‖ (`βC`, = 2√2·B/√κ for B ≥ 0); `β` is its extension, and
`transOp κ b hb B hB = −(γ κ)† ∘ β`, with ⟪z, transOp v⟫ = −⟪γ z, β v⟫ and, on trial fields,
= −∫ Σ_{i,k} conj(∂_i z_k)(b_i v_k + v_i b_k) ∂dx (`inner_transOp_toVκ`). -/

noncomputable section
namespace Karman.Wake
namespace VK
open MeasureTheory UniformSpace
open scoped ComplexConjugate

/-- Complex L²(Ω; ℂ^{2×2}), with `⟪F, G⟫ = ∫ Σ_{i,k} conj(F_{ik}) G_{ik} ∂dx`. -/
abbrev Grad : Type := Lp (EuclideanSpace ℂ (Idx × Idx)) 2 dx

/-- The gradient of a field as a function into `EuclideanSpace ℂ (Idx × Idx)`. -/
def gvec (f : Field ℂ) (x : Point) : EuclideanSpace ℂ (Idx × Idx) :=
  WithLp.toLp 2 (fun p : Idx × Idx => partialD p.1 f x p.2)

@[simp] lemma gvec_apply (f : Field ℂ) (x : Point) (p : Idx × Idx) :
    gvec f x p = partialD p.1 f x p.2 := rfl

lemma measurable_gvec (f : Field ℂ) : Measurable (gvec f) :=
  (PiLp.continuous_toLp (p := 2) (β := fun _ : Idx × Idx => ℂ)).measurable.comp
    (measurable_pi_lambda _ fun p => measurable_partialD f p.1 p.2)

lemma memLp_gvec {f : Field ℂ} (hf : LipSol f) : MemLp (gvec f) 2 dx := by
  obtain ⟨C, hC⟩ := hf.bound_partialD
  have hb : ∀ x, ‖gvec f x‖ ≤ Real.sqrt (∑ _p : Idx × Idx, C ^ 2) := by
    intro x
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
    have h0 : 0 ≤ ‖gvec f x p‖ := norm_nonneg _
    have h1 : ‖gvec f x p‖ ≤ C := hC p.1 p.2 x
    nlinarith
  have htop : MemLp (gvec f) ⊤ volume :=
    memLp_top_of_bound (measurable_gvec f).aestronglyMeasurable _ (ae_of_all _ hb)
  have h2 : MemLp (gvec f) 2 volume :=
    htop.mono_exponent_of_measure_support_ne_top (s := tsupport f)
      (fun x hx => by
        ext p
        simp [(vanish hx).2 p.1])
      hf.2.1.isCompact.measure_lt_top.ne le_top
  exact h2.restrict Ω

lemma gvec_add_ae {κ : ℝ} (u v : TestSol κ) :
    ∀ᵐ x ∂dx, gvec (u + v).val x = gvec u.val x + gvec v.val x := by
  filter_upwards [ae_restrict_of_ae u.lip.ae_diff, ae_restrict_of_ae v.lip.ae_diff] with x h1 h2
  ext p
  simp [gvec, TestSol.val_add, partialD_add h1 h2]

lemma gvec_smul_ae {κ : ℝ} (c : ℂ) (u : TestSol κ) :
    ∀ᵐ x ∂dx, gvec (c • u).val x = c • gvec u.val x := by
  filter_upwards [ae_restrict_of_ae u.lip.ae_diff] with x h1
  ext p
  simp [gvec, TestSol.val_smul, partialD_smul h1]

variable (κ : ℝ)

/-- The gradient of the trial fields in `Grad`, as a linear map. -/
def γ₀ₗ : TestSol κ →ₗ[ℂ] Grad where
  toFun u := (memLp_gvec u.lip).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (gvec_add_ae u v)
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (gvec_smul_ae c u)

lemma coeFn_γ₀ₗ (u : TestSol κ) : (γ₀ₗ κ u : Point → EuclideanSpace ℂ (Idx × Idx)) =ᵐ[dx] gvec u.val :=
  MemLp.coeFn_toLp (memLp_gvec u.lip)

/-- The L² pairing of two gradients. -/
theorem inner_γ₀ₗ (u v : TestSol κ) :
    inner ℂ (γ₀ₗ κ v) (γ₀ₗ κ u) =
      ∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i v.val x k) * partialD i u.val x k ∂dx := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_γ₀ₗ κ v, coeFn_γ₀ₗ κ u] with x hv hu
  rw [hv, hu, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [gvec_apply, RCLike.inner_apply']

theorem norm_γ₀ₗ_sq (u : TestSol κ) :
    ‖γ₀ₗ κ u‖ ^ 2 = ∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i u.val x k‖ ^ 2 ∂dx := by
  have h := inner_γ₀ₗ κ u u
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : (∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i u.val x k) * partialD i u.val x k ∂dx) =
      ((∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i u.val x k‖ ^ 2 ∂dx : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  rw [h2] at h
  have h4 : ((‖γ₀ₗ κ u‖ ^ 2 : ℝ) : ℂ) =
      ((∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i u.val x k‖ ^ 2 ∂dx : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact h
  exact Complex.ofReal_injective h4

variable [hκ : Fact (0 < κ)]

theorem norm_γ₀ₗ_sq_le (u : TestSol κ) : ‖γ₀ₗ κ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_γ₀ₗ_sq, @norm_sq_eq_re_inner ℂ, inner_eq, form,
    ← integral_re (integrable_jet κ u.lip u.lip)]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (integrable_jet κ u.lip u.lip).re (ae_of_all _ fun x => ?_)
  change _ ≤ (jet κ u.val u.val x).re
  rw [jet_self_re]
  have : 0 ≤ κ * ∑ k : Idx, ‖u.val x k‖ ^ 2 :=
    mul_nonneg hκ.out.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

theorem norm_γ₀ₗ_le (u : TestSol κ) : ‖γ₀ₗ κ u‖ ≤ ‖u‖ := by
  have h := norm_γ₀ₗ_sq_le κ u
  have ha := norm_nonneg (γ₀ₗ κ u)
  have hb := norm_nonneg u
  nlinarith

/-- `γ₀ κ : TestSol κ →L[ℂ] Grad`, u ↦ [∇u], with ‖γ₀ u‖ ≤ ‖u‖. -/
def γ₀ : TestSol κ →L[ℂ] Grad :=
  (γ₀ₗ κ).mkContinuous 1 fun u => by rw [one_mul]; exact norm_γ₀ₗ_le κ u

lemma γ₀_apply (u : TestSol κ) : γ₀ κ u = γ₀ₗ κ u := rfl

theorem norm_γ₀_le (u : TestSol κ) : ‖γ₀ κ u‖ ≤ ‖u‖ := norm_γ₀ₗ_le κ u

/-- `γ κ : V_κ →L[ℂ] Grad`, the extension of `γ₀ κ` to the completion. -/
def γ : Vκ κ →L[ℂ] Grad :=
  ContinuousLinearMap.extend (γ₀ κ) (Completion.toComplL : TestSol κ →L[ℂ] Completion (TestSol κ))

theorem γ_toVκ (u : TestSol κ) : γ κ (toVκ κ u) = γ₀ κ u := by
  have h := ContinuousLinearMap.extend_eq (γ₀ κ) Forms.dense_coe Forms.inducing_coe u
  simp only [Completion.coe_toComplL] at h
  exact h

theorem norm_γ_le (x : Vκ κ) : ‖γ κ x‖ ≤ ‖x‖ := by
  have hcl : IsClosed {x : Completion (TestSol κ) | ‖γ κ x‖ ≤ ‖(x : Vκ κ)‖} :=
    isClosed_le (γ κ).continuous.norm continuous_norm
  refine Completion.induction_on (p := fun x : Completion (TestSol κ) =>
    ‖γ κ x‖ ≤ ‖(x : Vκ κ)‖) x hcl fun u => ?_
  change ‖γ κ (toVκ κ u)‖ ≤ ‖toVκ κ u‖
  rw [γ_toVκ, norm_toVκ]
  exact norm_γ₀_le κ u

/-- The gradient operator `gradOp κ = (γ κ)† ∘L γ κ` on V_κ. -/
def gradOp : Vκ κ →L[ℂ] Vκ κ := ContinuousLinearMap.adjoint (γ κ) ∘L γ κ

theorem inner_gradOp (x y : Vκ κ) : inner ℂ y (gradOp κ x) = inner ℂ (γ κ y) (γ κ x) := by
  rw [gradOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- The form splits into gradient part plus κ times mass part, on trial fields. -/
theorem form_split (u v : TestSol κ) :
    form κ v.val u.val = inner ℂ (γ₀ κ v) (γ₀ κ u) + (κ : ℂ) * inner ℂ (ι₀ κ v) (ι₀ κ u) := by
  rw [γ₀_apply, γ₀_apply, ι₀_apply, ι₀_apply, inner_γ₀ₗ, inner_ι₀ₗ, form]
  obtain ⟨C, hC⟩ := v.lip.bound_partialD
  obtain ⟨D, hD⟩ := v.lip.bound
  have h1 : Integrable (fun x => ∑ i : Idx, ∑ k : Idx,
      conj (partialD i v.val x k) * partialD i u.val x k) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      (u.lip.integrable_partialD i k).bdd_mul
        ((Complex.continuous_conj.measurable.comp
          (measurable_partialD v.val i k)).aestronglyMeasurable)
        (ae_of_all _ fun x => by simpa using hC i k x)
  have h2 : Integrable (fun x => ∑ k : Idx, conj (v.val x k) * u.val x k) volume :=
    integrable_finsetSum _ fun k _ =>
      (u.lip.integrable_comp k).bdd_mul
        ((Complex.continuous_conj.comp
          ((continuous_apply k).comp v.lip.continuous)).aestronglyMeasurable)
        (ae_of_all _ fun x => by simpa using hD k x)
  have h1' : Integrable (fun x => ∑ i : Idx, ∑ k : Idx,
      conj (partialD i v.val x k) * partialD i u.val x k) dx := h1.restrict
  have h2' : Integrable (fun x => ∑ k : Idx, conj (v.val x k) * u.val x k) dx := h2.restrict
  rw [← integral_const_mul, ← integral_add h1' (h2'.const_mul _)]
  rfl

/-- 𝒦 = I − κ𝒩: `gradOp κ + κ • massOp κ = id` on V_κ. -/
theorem gradOp_add_massOp :
    gradOp κ + (κ : ℂ) • massOp κ = ContinuousLinearMap.id ℂ (Vκ κ) := by
  have key : ∀ v w : Vκ κ,
      inner ℂ v ((gradOp κ + (κ : ℂ) • massOp κ) w) = inner ℂ v w := by
    intro v w
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih y =>
      induction w using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih x =>
        change inner ℂ (toVκ κ y) ((gradOp κ + (κ : ℂ) • massOp κ) (toVκ κ x)) =
          inner ℂ (toVκ κ y) (toVκ κ x)
        rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
          inner_smul_right, inner_gradOp, inner_massOp, γ_toVκ, γ_toVκ, ι_toVκ, ι_toVκ,
          inner_toVκ, form_split]
  ext w
  exact ext_inner_left ℂ fun v => key v w

/-! ## The transport map β b and transOp κ b = −γ† ∘ β b -/

/-- (b_i v_k + v_i b_k)_{(i,k)} as a function into `EuclideanSpace ℂ (Idx × Idx)`. -/
def bvec (b : Point → Idx → ℝ) (f : Field ℂ) (x : Point) : EuclideanSpace ℂ (Idx × Idx) :=
  WithLp.toLp 2 (fun p : Idx × Idx => (b x p.1 : ℂ) * f x p.2 + f x p.1 * (b x p.2 : ℂ))

@[simp] lemma bvec_apply (b : Point → Idx → ℝ) (f : Field ℂ) (x : Point) (p : Idx × Idx) :
    bvec b f x p = (b x p.1 : ℂ) * f x p.2 + f x p.1 * (b x p.2 : ℂ) := rfl

lemma bvec_sq_le {b : Point → Idx → ℝ} {B : ℝ} (hB : ∀ x k, |b x k| ≤ B) (f : Field ℂ) (x : Point) :
    ‖bvec b f x‖ ^ 2 ≤ 8 * B ^ 2 * ‖vec f x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hp : ∀ p : Idx × Idx, ‖bvec b f x p‖ ^ 2 ≤ 2 * B ^ 2 * (‖f x p.1‖ ^ 2 + ‖f x p.2‖ ^ 2) := by
    intro p
    have h1 : ‖bvec b f x p‖ ≤ B * ‖f x p.2‖ + ‖f x p.1‖ * B := by
      rw [bvec_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB x p.1) (norm_nonneg _)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB x p.2) (norm_nonneg _)
    have h0 := norm_nonneg (bvec b f x p)
    have ha := norm_nonneg (f x p.1)
    have hc := norm_nonneg (f x p.2)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x 0)
    nlinarith [sq_nonneg (‖f x p.1‖ - ‖f x p.2‖)]
  refine (Finset.sum_le_sum fun p _ => hp p).trans (le_of_eq ?_)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vec_apply]
  ring

variable {κ}

lemma memLp_bvec {b : Point → Idx → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ x k, |b x k| ≤ B)
    {f : Field ℂ} (hf : LipSol f) : MemLp (bvec b f) 2 dx := by
  have hc : Continuous (vec f) :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Idx => ℂ)).comp hf.continuous
  have hs : HasCompactSupport (vec f) :=
    hf.2.1.comp_left (g := WithLp.toLp 2) (WithLp.toLp_zero 2)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  have hm : Measurable (bvec b f) := by
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Idx × Idx => ℂ)).measurable.comp
      (measurable_pi_lambda _ fun p => ?_)
    have hb1 : Measurable fun x => (b x p.1 : ℂ) :=
      Complex.measurable_ofReal.comp ((measurable_pi_apply p.1).comp hb)
    have hb2 : Measurable fun x => (b x p.2 : ℂ) :=
      Complex.measurable_ofReal.comp ((measurable_pi_apply p.2).comp hb)
    have hf1 : Measurable fun x => f x p.1 :=
      ((continuous_apply p.1).comp hf.continuous).measurable
    have hf2 : Measurable fun x => f x p.2 :=
      ((continuous_apply p.2).comp hf.continuous).measurable
    exact (hb1.mul hf2).add (hf1.mul hb2)
  have hbd : ∀ x, ‖bvec b f x‖ ≤ Real.sqrt (8 * B ^ 2 * C ^ 2) := by
    intro x
    rw [← Real.sqrt_sq (norm_nonneg (bvec b f x))]
    refine Real.sqrt_le_sqrt ((bvec_sq_le hB f x).trans ?_)
    have h1 : ‖vec f x‖ ≤ C := hC x
    have h0 := norm_nonneg (vec f x)
    have : ‖vec f x‖ ^ 2 ≤ C ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have htop : MemLp (bvec b f) ⊤ volume :=
    memLp_top_of_bound hm.aestronglyMeasurable _ (ae_of_all _ hbd)
  have h2 : MemLp (bvec b f) 2 volume :=
    htop.mono_exponent_of_measure_support_ne_top (s := tsupport f)
      (fun x hx => by
        ext p
        simp [(vanish hx).1])
      hf.2.1.isCompact.measure_lt_top.ne le_top
  exact h2.restrict Ω

variable (κ)
variable (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)

/-- v ↦ [(b_i v_k + v_i b_k)_{(i,k)}], as a linear map of the trial fields into `Grad`. -/
def β₀ₗ : TestSol κ →ₗ[ℂ] Grad where
  toFun u := (memLp_bvec hb hB u.lip).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
    ext p
    simp only [bvec_apply, TestSol.val_add, Pi.add_apply, PiLp.add_apply]
    ring
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => ?_)
    ext p
    simp only [bvec_apply, TestSol.val_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma coeFn_β₀ₗ (u : TestSol κ) :
    (β₀ₗ κ b hb B hB u : Point → EuclideanSpace ℂ (Idx × Idx)) =ᵐ[dx] bvec b u.val :=
  MemLp.coeFn_toLp (memLp_bvec hb hB u.lip)

theorem norm_β₀ₗ_sq (u : TestSol κ) :
    ‖β₀ₗ κ b hb B hB u‖ ^ 2 = ∫ x, ‖bvec b u.val x‖ ^ 2 ∂dx := by
  have h : inner ℂ (β₀ₗ κ b hb B hB u) (β₀ₗ κ b hb B hB u) =
      ∫ x, ((‖bvec b u.val x‖ ^ 2 : ℝ) : ℂ) ∂dx := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_β₀ₗ κ b hb B hB u] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    simp
  rw [inner_self_eq_norm_sq_to_K, integral_complex_ofReal] at h
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)

theorem norm_β₀ₗ_sq_le (u : TestSol κ) :
    ‖β₀ₗ κ b hb B hB u‖ ^ 2 ≤ 8 * B ^ 2 * (‖u‖ ^ 2 / κ) := by
  have hk := hκ.out
  have hint : Integrable (fun x => ‖vec u.val x‖ ^ 2) dx :=
    (memLp_vec u.lip).integrable_norm_pow (by norm_num)
  have hv : ∫ x, ‖vec u.val x‖ ^ 2 ∂dx = ∫ x, ∑ k : Idx, ‖u.val x k‖ ^ 2 ∂dx :=
    integral_congr_ae (ae_of_all _ fun x => by
      show ‖vec u.val x‖ ^ 2 = ∑ k : Idx, ‖u.val x k‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq]; rfl)
  have hl : ∫ x, ∑ k : Idx, ‖u.val x k‖ ^ 2 ∂dx ≤ ‖u‖ ^ 2 / κ := by
    rw [le_div_iff₀ hk, mul_comm]; exact l2_sq_le κ u
  rw [norm_β₀ₗ_sq]
  calc ∫ x, ‖bvec b u.val x‖ ^ 2 ∂dx ≤ ∫ x, 8 * B ^ 2 * ‖vec u.val x‖ ^ 2 ∂dx :=
        integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hint.const_mul _)
          (ae_of_all _ fun x => bvec_sq_le hB _ x)
    _ = 8 * B ^ 2 * ∫ x, ‖vec u.val x‖ ^ 2 ∂dx := integral_const_mul _ _
    _ ≤ 8 * B ^ 2 * (‖u‖ ^ 2 / κ) := by
        rw [hv]; exact mul_le_mul_of_nonneg_left hl (by positivity)

/-- The constant of β: √(8 B² / κ) = 2√2·B/√κ for B ≥ 0. -/
def βC : ℝ := Real.sqrt (8 * B ^ 2 / κ)

theorem norm_β₀ₗ_le (u : TestSol κ) : ‖β₀ₗ κ b hb B hB u‖ ≤ βC κ B * ‖u‖ := by
  have h := norm_β₀ₗ_sq_le κ b hb B hB u
  have e : 8 * B ^ 2 * (‖u‖ ^ 2 / κ) = (βC κ B * ‖u‖) ^ 2 := by
    rw [mul_pow, βC, Real.sq_sqrt (by have := hκ.out; positivity)]
    ring
  rw [e] at h
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by unfold βC; positivity)] at this

/-- `β₀ b : TestSol κ →L[ℂ] Grad`, with ‖β₀ b v‖ ≤ √(8B²/κ)·‖v‖. -/
def β₀ : TestSol κ →L[ℂ] Grad :=
  (β₀ₗ κ b hb B hB).mkContinuous (βC κ B) (norm_β₀ₗ_le κ b hb B hB)

lemma β₀_apply (u : TestSol κ) : β₀ κ b hb B hB u = β₀ₗ κ b hb B hB u := rfl

/-- `β b : V_κ →L[ℂ] Grad`, the extension of `β₀ b`. -/
def β : Vκ κ →L[ℂ] Grad :=
  ContinuousLinearMap.extend (β₀ κ b hb B hB)
    (Completion.toComplL : TestSol κ →L[ℂ] Completion (TestSol κ))

theorem β_toVκ (u : TestSol κ) : β κ b hb B hB (toVκ κ u) = β₀ κ b hb B hB u := by
  have h := ContinuousLinearMap.extend_eq (β₀ κ b hb B hB) Forms.dense_coe Forms.inducing_coe u
  simp only [Completion.coe_toComplL] at h
  exact h

theorem norm_β_le (x : Vκ κ) : ‖β κ b hb B hB x‖ ≤ βC κ B * ‖x‖ := by
  have hcl : IsClosed {x : Completion (TestSol κ) | ‖β κ b hb B hB x‖ ≤ βC κ B * ‖(x : Vκ κ)‖} :=
    isClosed_le (β κ b hb B hB).continuous.norm (continuous_const.mul continuous_norm)
  refine Completion.induction_on (p := fun x : Completion (TestSol κ) =>
    ‖β κ b hb B hB x‖ ≤ βC κ B * ‖(x : Vκ κ)‖) x hcl fun u => ?_
  change ‖β κ b hb B hB (toVκ κ u)‖ ≤ βC κ B * ‖toVκ κ u‖
  rw [β_toVκ, norm_toVκ]
  exact norm_β₀ₗ_le κ b hb B hB u

/-- The transport operator `transOp κ b = −(γ κ)† ∘L β b` on V_κ. -/
def transOp : Vκ κ →L[ℂ] Vκ κ := -(ContinuousLinearMap.adjoint (γ κ) ∘L β κ b hb B hB)

theorem inner_transOp (v z : Vκ κ) :
    inner ℂ z (transOp κ b hb B hB v) = -(inner ℂ (γ κ z) (β κ b hb B hB v)) := by
  rw [transOp, ContinuousLinearMap.neg_apply, inner_neg_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- On trial fields: ⟪z, transOp v⟫ = −∫ Σ_{i,k} conj(∂_i z_k)(b_i v_k + v_i b_k) ∂dx. -/
theorem inner_transOp_toVκ (v z : TestSol κ) :
    inner ℂ (toVκ κ z) (transOp κ b hb B hB (toVκ κ v)) =
      -∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i z.val x k) *
        ((b x i : ℂ) * v.val x k + v.val x i * (b x k : ℂ)) ∂dx := by
  rw [inner_transOp, γ_toVκ, β_toVκ, γ₀_apply, β₀_apply, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_γ₀ₗ κ z, coeFn_β₀ₗ κ b hb B hB v] with x hz hv
  rw [hz, hv, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [gvec_apply, bvec_apply, RCLike.inner_apply']

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.γ₀
#print axioms Karman.Wake.VK.norm_γ_le
#print axioms Karman.Wake.VK.inner_gradOp
#print axioms Karman.Wake.VK.gradOp_add_massOp
#print axioms Karman.Wake.VK.norm_β_le
#print axioms Karman.Wake.VK.inner_transOp
#print axioms Karman.Wake.VK.inner_transOp_toVκ
