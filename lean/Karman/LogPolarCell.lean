import Karman.TensorPoincare
import Karman.Statement
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.Jacobian

/-! # One cell of the separation mesh in log-polar coordinates

Spec: `../notes/lean/logpolar-cell-spec.md`. `lp (ξ, θ) = (e^ξ cos θ, e^ξ sin θ)`.
-/

noncomputable section
namespace Karman.Wake.LogPolar
open MeasureTheory Set Real
open scoped ComplexConjugate NNReal ENNReal

/-- The log-polar map `(ξ, θ) ↦ (e^ξ cos θ, e^ξ sin θ)`. -/
def lp (q : ℝ × ℝ) : Point := (exp q.1 * cos q.2, exp q.1 * sin q.2)

/-- Its derivative. -/
def Dlp (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((exp q.1 * cos q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(exp q.1 * sin q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((exp q.1 * sin q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (exp q.1 * cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma lp_eq (q : ℝ × ℝ) : lp q = polarCoord.symm (exp q.1, q.2) := by
  rw [polarCoord_symm_apply]; rfl

lemma hasFDerivAt_lp (q : ℝ × ℝ) : HasFDerivAt lp (Dlp q) q := by
  have he : HasFDerivAt (fun q : ℝ × ℝ => exp q.1) (exp q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasDerivAt_exp q.1).comp_hasFDerivAt q hasFDerivAt_fst
  have hc := (hasDerivAt_cos q.2).comp_hasFDerivAt q (hasFDerivAt_snd (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hs := (hasDerivAt_sin q.2).comp_hasFDerivAt q (hasFDerivAt_snd (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h := (he.mul hc).prodMk (he.mul hs)
  refine h.congr_fderiv ?_
  ext <;> simp [Dlp] <;> ring

lemma Dlp_apply (q v : ℝ × ℝ) : Dlp q v =
    (exp q.1 * cos q.2 * v.1 - exp q.1 * sin q.2 * v.2,
     exp q.1 * sin q.2 * v.1 + exp q.1 * cos q.2 * v.2) := by
  simp [Dlp, sub_eq_add_neg]

lemma det_Dlp (q : ℝ × ℝ) : (Dlp q).det = exp (2 * q.1) := by
  have h := Matrix.toLin_finTwoProd_toContinuousLinearMap (exp q.1 * cos q.2) (-(exp q.1 * sin q.2))
    (exp q.1 * sin q.2) (exp q.1 * cos q.2)
  rw [Dlp, ← h, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of,
    two_mul, exp_add]
  linear_combination (exp q.1 * exp q.1) * sin_sq_add_cos_sq q.2

/-- The strip on which `lp` is injective (closed at θ = π, so the cells on the upstream axis are covered). -/
def strip : Set (ℝ × ℝ) := univ ×ˢ Ioc (-π) π

lemma injOn_lp {S : Set (ℝ × ℝ)} (hS : S ⊆ strip) : InjOn lp S := by
  intro q hq q' hq' h
  simp only [lp, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have sq : ∀ r : ℝ × ℝ, exp r.1 ^ 2 = (exp r.1 * cos r.2) ^ 2 + (exp r.1 * sin r.2) ^ 2 := fun r => by
    linear_combination (-(exp r.1) ^ 2) * sin_sq_add_cos_sq r.2
  have he : exp q.1 = exp q'.1 := by
    have : exp q.1 ^ 2 = exp q'.1 ^ 2 := by rw [sq q, sq q', h1, h2]
    exact (pow_left_inj₀ (exp_pos _).le (exp_pos _).le two_ne_zero).1 this
  have hc : cos q.2 = cos q'.2 := by
    rw [he] at h1; exact mul_left_cancel₀ (exp_pos _).ne' h1
  have hs : sin q.2 = sin q'.2 := by
    rw [he] at h2; exact mul_left_cancel₀ (exp_pos _).ne' h2
  have harg : ∀ r ∈ S, Complex.arg ((cos r.2 : ℂ) + (sin r.2 : ℂ) * Complex.I) = r.2 := fun r hr => by
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I (hS hr).2
  have ht : q.2 = q'.2 := by rw [← harg q hq, ← harg q' hq', hc, hs]
  exact Prod.ext (exp_injective he) ht

/-- **Change of variables** (target 1, Bochner form, no integrability needed). -/
theorem integral_image_lp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hS : S ⊆ strip) (g : Point → E) :
    ∫ x in lp '' S, g x = ∫ q in S, exp (2 * q.1) • g (lp q) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hSm
    (fun q _ => (hasFDerivAt_lp q).hasFDerivWithinAt) (injOn_lp hS)]
  simp_rw [det_Dlp, abs_of_pos (exp_pos _)]

/-- **Change of variables** (target 1, lintegral form). -/
theorem lintegral_image_lp {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S) (hS : S ⊆ strip)
    (g : Point → ℝ≥0∞) :
    ∫⁻ x in lp '' S, g x = ∫⁻ q in S, ENNReal.ofReal (exp (2 * q.1)) * g (lp q) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm
    (fun q _ => (hasFDerivAt_lp q).hasFDerivWithinAt) (injOn_lp hS)]
  simp_rw [det_Dlp, abs_of_pos (exp_pos _)]

lemma continuous_lp : Continuous lp := by unfold lp; fun_prop

/-- A null set pulls back to a null subset of `S` under `lp`. -/
lemma ae_lp_not_mem {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S) (hS : S ⊆ strip) {D : Set Point}
    (hD : volume D = 0) : ∀ᵐ q ∂(volume.restrict S), lp q ∉ D := by
  set D' := toMeasurable volume D
  have hD'm : MeasurableSet D' := measurableSet_toMeasurable _ _
  have hD'0 : volume D' = 0 := by rw [measure_toMeasurable]; exact hD
  have h0 : ∫⁻ x in lp '' S, D'.indicator 1 x = 0 := by
    rw [lintegral_indicator_one hD'm, Measure.restrict_apply hD'm]
    exact measure_mono_null (fun x hx => hx.1) hD'0
  rw [lintegral_image_lp hSm hS] at h0
  have hmeas : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (exp (2 * q.1)) * D'.indicator 1 (lp q))
      (volume.restrict S) := by
    refine (Measurable.mul ?_ ?_).aemeasurable
    · exact ENNReal.measurable_ofReal.comp (by fun_prop)
    · exact (measurable_one.indicator hD'm).comp continuous_lp.measurable
  rw [lintegral_eq_zero_iff' hmeas] at h0
  filter_upwards [h0] with q hq hmem
  have h1 : D'.indicator (1 : Point → ℝ≥0∞) (lp q) = 1 :=
    indicator_of_mem (subset_toMeasurable _ _ hmem) _
  simp only [Pi.zero_apply, h1, mul_one, ENNReal.ofReal_eq_zero] at hq
  exact absurd hq (not_le.2 (exp_pos _))


/-! ## Dirichlet identity (target 2) -/

/-- `Σ_{i,k} |∂_i w_k|²`. -/
def gradSq (w : Point → Idx → ℂ) (x : Point) : ℝ := ∑ i : Idx, ∑ k : Idx, ‖partialD i w x k‖ ^ 2

lemma fderiv_comp_lp {w : Point → Idx → ℂ} {q : ℝ × ℝ} (hw : DifferentiableAt ℝ w (lp q))
    (k : Idx) (e : ℝ × ℝ) :
    fderiv ℝ (fun q => w (lp q) k) q e = fderiv ℝ w (lp q) (Dlp q e) k := by
  have h : HasFDerivAt (fun q => w (lp q)) ((fderiv ℝ w (lp q)).comp (Dlp q)) q :=
    hw.hasFDerivAt.comp q (hasFDerivAt_lp q)
  have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℂ) k).hasFDerivAt).comp q h
  rw [show (fun q => w (lp q) k) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℂ) k) ∘
    (fun q => w (lp q)) from rfl, h2.fderiv]
  rfl

lemma clm_pair (L : Point →L[ℝ] (Idx → ℂ)) (a c : ℝ) : L (a, c) = a • L (1, 0) + c • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp

lemma norm_rot (e c s : ℝ) (hcs : s ^ 2 + c ^ 2 = 1) (A B : ℂ) :
    ‖(e * c) • A + (e * s) • B‖ ^ 2 + ‖(-(e * s)) • A + (e * c) • B‖ ^ 2 =
      e ^ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (e ^ 2 * (A.re * A.re + A.im * A.im + B.re * B.re + B.im * B.im)) * hcs

/-- **Dirichlet identity, pointwise.** -/
lemma dirichlet_pt {w : Point → Idx → ℂ} {q : ℝ × ℝ} (hw : DifferentiableAt ℝ w (lp q)) (k : Idx) :
    ‖fderiv ℝ (fun q => w (lp q) k) q (1, 0)‖ ^ 2 + ‖fderiv ℝ (fun q => w (lp q) k) q (0, 1)‖ ^ 2 =
      exp (2 * q.1) * (‖partialD 0 w (lp q) k‖ ^ 2 + ‖partialD 1 w (lp q) k‖ ^ 2) := by
  have e2 : exp (2 * q.1) = exp q.1 ^ 2 := by rw [two_mul, exp_add, pow_two]
  have p0 : partialD 0 w (lp q) = fderiv ℝ w (lp q) (1, 0) := by simp [partialD, axis]
  have p1 : partialD 1 w (lp q) = fderiv ℝ w (lp q) (0, 1) := by simp [partialD, axis]
  have h := norm_rot (exp q.1) (cos q.2) (sin q.2) (sin_sq_add_cos_sq q.2)
    (fderiv ℝ w (lp q) (1, 0) k) (fderiv ℝ w (lp q) (0, 1) k)
  rw [p0, p1, fderiv_comp_lp hw, fderiv_comp_lp hw, Dlp_apply, Dlp_apply, e2]
  simp only [mul_one, mul_zero, sub_zero, add_zero, zero_sub, zero_add]
  rw [clm_pair _ (exp q.1 * cos q.2) (exp q.1 * sin q.2),
    clm_pair _ (-(exp q.1 * sin q.2)) (exp q.1 * cos q.2)]
  simp only [Pi.add_apply, Pi.smul_apply]
  exact h

/-- **Dirichlet identity, integrated** (target 2): with `v_k = w_k ∘ lp`,
`∫_S Σ_k (|∂_ξ v_k|² + |∂_θ v_k|²) = ∫_{lp(S)} Σ_{i,k} |∂_i w_k|²` for `w` Lipschitz. -/
theorem dirichlet_integral {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S) (hS : S ⊆ strip)
    {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w) :
    ∫ q in S, ∑ k : Idx, (‖fderiv ℝ (fun q => w (lp q) k) q (1, 0)‖ ^ 2 +
      ‖fderiv ℝ (fun q => w (lp q) k) q (0, 1)‖ ^ 2) = ∫ x in lp '' S, gradSq w x := by
  rw [integral_image_lp hSm hS]
  refine integral_congr_ae ?_
  have hD : volume {x : Point | ¬ DifferentiableAt ℝ w x} = 0 := by
    have := hw.ae_differentiableAt (μ := (volume : Measure Point))
    rwa [ae_iff] at this
  filter_upwards [ae_lp_not_mem hSm hS hD] with q hq
  have hdq : DifferentiableAt ℝ w (lp q) := not_not.1 hq
  simp only [gradSq, Fin.sum_univ_two, dirichlet_pt hdq, smul_eq_mul]
  ring

/-! ## Lipschitz on the cell (target 3) -/

lemma contDiff_lp : ContDiff ℝ 1 lp := by unfold lp; fun_prop

lemma lipschitzOn_lp {S : Set (ℝ × ℝ)} (hSc : IsCompact S) (hSv : Convex ℝ S) :
    ∃ L : ℝ≥0, LipschitzOnWith L lp S := by
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn
    (contDiff_lp.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C.toNNReal, Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => (hasFDerivAt_lp x).differentiableAt) (fun x hx => ?_) hSv⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (hC x hx).trans (le_max_left _ _)

/-- `v_k = w_k ∘ lp` is Lipschitz on a compact convex `S` (target 3). -/
theorem lipschitzOn_comp {S : Set (ℝ × ℝ)} (hSc : IsCompact S) (hSv : Convex ℝ S)
    {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w) (k : Idx) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun q => w (lp q) k) S := by
  obtain ⟨L, hL⟩ := lipschitzOn_lp hSc hSv
  exact ⟨1 * (K * L), (LipschitzWith.eval k).comp_lipschitzOnWith (hw.comp_lipschitzOnWith hL)⟩

/-! ## The pointwise algebra of the cell step -/

/-- The quadratic form `⟨z, A z⟩ = Σ_{i,j} A_{ij} Re(z̄_i z_j)` of a real matrix on `ℂ²`. -/
def qf (A : Matrix Idx Idx ℝ) (z : Idx → ℂ) : ℝ := ∑ i : Idx, ∑ j : Idx, A i j * (conj (z i) * z j).re

/-- `|z|² = Σ_k |z_k|²`. -/
def nsq (z : Idx → ℂ) : ℝ := ∑ k : Idx, ‖z k‖ ^ 2

/-- A real matrix acting on `ℂ²`. -/
def rmul (A : Matrix Idx Idx ℝ) (z : Idx → ℂ) : Idx → ℂ := fun i => ∑ j : Idx, (A i j : ℂ) * z j

lemma qf_smul (c : ℝ) (A : Matrix Idx Idx ℝ) (z : Idx → ℂ) : qf (c • A) z = c * qf A z := by
  simp only [qf, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma qf_add (A S : Matrix Idx Idx ℝ) (z : Idx → ℂ) : qf (A + S) z = qf A z + qf S z := by
  simp only [qf, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- For a symmetric `S`, `⟨z, S² z⟩ = |S z|²`. -/
lemma qf_mul_self {S : Matrix Idx Idx ℝ} (hS : ∀ i j, S i j = S j i) (z : Idx → ℂ) :
    qf (S * S) z = nsq (rmul S z) := by
  have h10 := hS 1 0
  simp only [qf, nsq, rmul, Matrix.mul_apply, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rw [h10]; ring

/-- The form on a complex vector is the form on its real and imaginary parts. -/
lemma qf_le_of_real {A : Matrix Idx Idx ℝ} {u : ℝ}
    (hA : ∀ z : Idx → ℝ, ∑ i : Idx, ∑ j : Idx, A i j * z i * z j ≤ u * ∑ i : Idx, z i ^ 2)
    (z : Idx → ℂ) : qf A z ≤ u * nsq z := by
  have h1 := hA fun i => (z i).re
  have h2 := hA fun i => (z i).im
  have e1 : qf A z = (∑ i : Idx, ∑ j : Idx, A i j * (z i).re * (z j).re) +
      ∑ i : Idx, ∑ j : Idx, A i j * (z i).im * (z j).im := by
    simp only [qf, Fin.sum_univ_two, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have e2 : nsq z = (∑ i : Idx, (z i).re ^ 2) + ∑ i : Idx, (z i).im ^ 2 := by
    simp only [nsq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e1, e2]; linarith

/-- Expansion of the form on `p + y` for symmetric `A`. -/
lemma qf_add_vec {A : Matrix Idx Idx ℝ} (hA : ∀ i j, A i j = A j i) (p y : Idx → ℂ) :
    qf A (p + y) = qf A p + 2 * ∑ i : Idx, (conj (rmul A p i) * y i).re + qf A y := by
  have h10 := hA 1 0
  simp only [qf, rmul, Fin.sum_univ_two, Pi.add_apply, map_add, map_mul, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rw [h10]; ring

lemma rmul_sub (A B : Matrix Idx Idx ℝ) (p : Idx → ℂ) (i : Idx) :
    rmul A p i = rmul (A - B) p i + rmul B p i := by
  simp only [rmul, Matrix.sub_apply, Complex.ofReal_sub, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Young: `2 Re(c̄ y) ≤ |c|²/τ + τ|y|²`. -/
lemma young (c y : ℂ) {τ : ℝ} (hτ : 0 < τ) : 2 * (conj c * y).re ≤ ‖c‖ ^ 2 / τ + τ * ‖y‖ ^ 2 := by
  have h1 : (conj c * y).re ≤ ‖c‖ * ‖y‖ := by
    have := Complex.re_le_norm (conj c * y)
    rwa [norm_mul, Complex.norm_conj] at this
  have h2 : 2 * (‖c‖ * ‖y‖) ≤ ‖c‖ ^ 2 / τ + τ * ‖y‖ ^ 2 := by
    rw [div_add' _ _ _ hτ.ne', le_div_iff₀ hτ]
    nlinarith [sq_nonneg (‖c‖ - τ * ‖y‖)]
  linarith

/-- **The cell step, pointwise.** -/
lemma cell_pt {A B : Matrix Idx Idx ℝ} (hA : ∀ i j, A i j = A j i) {τ u : ℝ} (hτ : 0 < τ)
    (p y : Idx → ℂ) (hy : qf A y ≤ u * nsq y) :
    qf A (p + y) ≤ (qf A p + nsq (rmul (A - B) p) / τ) +
      2 * ∑ i : Idx, (conj (rmul B p i) * y i).re + (u + τ) * nsq y := by
  rw [qf_add_vec hA]
  have hy0 := young (rmul (A - B) p 0) (y 0) hτ
  have hy1 := young (rmul (A - B) p 1) (y 1) hτ
  simp only [nsq, Fin.sum_univ_two, rmul_sub A B p 0, rmul_sub A B p 1, map_add, add_mul,
    Complex.add_re] at hy ⊢
  rw [add_div]
  linarith

/-! ## Bounded measurable functions on a cell -/

section BM
variable {S : Set (ℝ × ℝ)}

/-- `f` is a.e.-strongly measurable and essentially bounded on `S`. -/
def BM (S : Set (ℝ × ℝ)) {E : Type*} [NormedAddCommGroup E] (f : ℝ × ℝ → E) : Prop :=
  AEStronglyMeasurable f (volume.restrict S) ∧ ∃ C : ℝ, ∀ᵐ q ∂(volume.restrict S), ‖f q‖ ≤ C

lemma BM.integrableOn {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E} (h : BM S f)
    (hS : volume S ≠ ⊤) : IntegrableOn f S := by
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS
  obtain ⟨C, hC⟩ := h.2
  exact Integrable.of_bound h.1 C hC

lemma BM.of_continuous {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E} (hS : IsCompact S)
    (hf : Continuous f) : BM S f := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.aestronglyMeasurable, C, (ae_restrict_iff' hS.measurableSet).2 (ae_of_all _ hC)⟩

lemma BM.add {E : Type*} [NormedAddCommGroup E] {f g : ℝ × ℝ → E} (hf : BM S f) (hg : BM S g) :
    BM S (fun q => f q + g q) := by
  obtain ⟨C, hC⟩ := hf.2; obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.add hg.1, C + D, ?_⟩
  filter_upwards [hC, hD] with q h1 h2
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma BM.sub {E : Type*} [NormedAddCommGroup E] {f g : ℝ × ℝ → E} (hf : BM S f) (hg : BM S g) :
    BM S (fun q => f q - g q) := by
  obtain ⟨C, hC⟩ := hf.2; obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.sub hg.1, C + D, ?_⟩
  filter_upwards [hC, hD] with q h1 h2
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

lemma BM.mul {R : Type*} [NormedRing R] {f g : ℝ × ℝ → R} (hf : BM S f) (hg : BM S g) :
    BM S (fun q => f q * g q) := by
  obtain ⟨C, hC⟩ := hf.2; obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.mul hg.1, C * D, ?_⟩
  filter_upwards [hC, hD] with q h1 h2
  exact (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))

lemma BM.const {E : Type*} [NormedAddCommGroup E] (c : E) : BM S (fun _ => c) :=
  ⟨aestronglyMeasurable_const, ‖c‖, ae_of_all _ fun _ => le_rfl⟩

lemma BM.sum {E : Type*} [NormedAddCommGroup E] {f : Idx → ℝ × ℝ → E} (hf : ∀ i, BM S (f i)) :
    BM S (fun q => ∑ i : Idx, f i q) := by
  simp only [Fin.sum_univ_two]; exact (hf 0).add (hf 1)

lemma BM.re {f : ℝ × ℝ → ℂ} (hf : BM S f) : BM S (fun q => (f q).re) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨Complex.continuous_re.comp_aestronglyMeasurable hf.1, C, ?_⟩
  filter_upwards [hC] with q h
  exact (Complex.abs_re_le_norm _).trans h

lemma BM.conj {f : ℝ × ℝ → ℂ} (hf : BM S f) : BM S (fun q => conj (f q)) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨Complex.continuous_conj.comp_aestronglyMeasurable hf.1, C, ?_⟩
  filter_upwards [hC] with q h
  rwa [Complex.norm_conj]

lemma BM.ofReal {f : ℝ × ℝ → ℝ} (hf : BM S f) : BM S (fun q => (f q : ℂ)) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hf.1, C, ?_⟩
  filter_upwards [hC] with q h
  rwa [Complex.norm_real]

lemma BM.normsq {f : ℝ × ℝ → ℂ} (hf : BM S f) : BM S (fun q => ‖f q‖ ^ 2) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨(continuous_norm.comp_aestronglyMeasurable hf.1).pow 2, C * C, ?_⟩
  filter_upwards [hC] with q h
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul h h (norm_nonneg _) ((norm_nonneg _).trans h)

lemma BM.div_const {f : ℝ × ℝ → ℝ} (hf : BM S f) (c : ℝ) : BM S (fun q => f q / c) := by
  simp_rw [div_eq_mul_inv]; exact hf.mul (BM.const _)

lemma BM.qf {A : ℝ × ℝ → Matrix Idx Idx ℝ} {z : ℝ × ℝ → Idx → ℂ} (hA : ∀ i j, BM S (fun q => A q i j))
    (hz : ∀ k, BM S (fun q => z q k)) : BM S (fun q => qf (A q) (z q)) :=
  BM.sum fun i => BM.sum fun j => (hA i j).mul ((hz i).conj.mul (hz j)).re

lemma BM.rmul {A : ℝ × ℝ → Matrix Idx Idx ℝ} {z : ℝ × ℝ → Idx → ℂ}
    (hA : ∀ i j, BM S (fun q => A q i j)) (hz : ∀ k, BM S (fun q => z q k)) (i : Idx) :
    BM S (fun q => rmul (A q) (z q) i) :=
  BM.sum fun j => (hA i j).ofReal.mul (hz j)

lemma BM.nsq {z : ℝ × ℝ → Idx → ℂ} (hz : ∀ k, BM S (fun q => z q k)) :
    BM S (fun q => nsq (z q)) :=
  BM.sum fun k => (hz k).normsq

end BM

lemma tensorPoly_continuous {m₁ m₂ : ℕ} {P : ℝ × ℝ → ℂ}
    (h : Poinc.IsTensorPoly m₁ m₂ P) : Continuous P := by
  obtain ⟨c, hc⟩ := h
  rw [show P = _ from funext hc]
  fun_prop

/-! ## The cell inequality (target 4) -/

/-- `Ñ(ξ, θ) = e^{2ξ} N(lp(ξ, θ))`. -/
def Ntil (N : Point → Matrix Idx Idx ℝ) (q : ℝ × ℝ) : Matrix Idx Idx ℝ := exp (2 * q.1) • N (lp q)

lemma Ntil_apply (N : Point → Matrix Idx Idx ℝ) (q : ℝ × ℝ) (i j : Idx) :
    Ntil N q i j = exp (2 * q.1) * N (lp q) i j := rfl

lemma norm_partialD_le {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w) (i k : Idx)
    (x : Point) : ‖partialD i w x k‖ ≤ K := by
  have h1 : ‖axis i‖ ≤ 1 := by fin_cases i <;> simp [axis]
  calc ‖partialD i w x k‖ ≤ ‖fderiv ℝ w x (axis i)‖ := norm_le_pi_norm (fderiv ℝ w x (axis i)) k
    _ ≤ ‖fderiv ℝ w x‖ * ‖axis i‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hw) h1 (norm_nonneg _) K.2
    _ = K := mul_one _

/-- **The cell inequality.** `Q = [ξ₀, ξ₀+a] × [θ₀, θ₀+b]` with `-π < θ₀ < θ₀ + b ≤ π`, `w` Lipschitz,
`v_k = w_k ∘ lp`, `N` symmetric, measurable and bounded on `lp(Q)`, `Ñ = e^{2ξ} N ∘ lp`, `B` any constant
matrix (symmetry of `B` is needed only for the form `⟨P, (Ñ - B)² P⟩` of `cell_ineq_spec`), `⟨z, Ñ z⟩ ≤ u |z|²` on `Q` for real `z`, `0 < τ`, `0 ≤ u + τ`. Then the componentwise tensor
projection `P` of `v` (bidegree `≤ (m₁, m₂)`, orthogonality on `Q`) satisfies
`∫_{lp(Q)} ⟨w, N w⟩ ≤ ∫_Q (⟨P, Ñ P⟩ + |(Ñ - B) P|²/τ) + (u + τ) max(a²/M₁, b²/M₂) ∫_{lp(Q)} Σ|∂_i w_k|²`. -/
theorem cell_ineq {m₁ m₂ : ℕ} {M₁ M₂ : ℝ} (h₁ : Poinc.ProjPoincare m₁ M₁) (h₂ : Poinc.ProjPoincare m₂ M₂)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) {ξ₀ a θ₀ b : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ₀ : -π < θ₀)
    (hθ₁ : θ₀ + b ≤ π) {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w)
    {N : Point → Matrix Idx Idx ℝ} (hNm : ∀ i j, Measurable fun x => N x i j)
    (hNs : ∀ x i j, N x i j = N x j i) {C : ℝ}
    (hNb : ∀ x ∈ lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), ∀ i j, |N x i j| ≤ C)
    (B : Matrix Idx Idx ℝ) {τ u : ℝ} (hτ : 0 < τ) (huτ : 0 ≤ u + τ)
    (hu : ∀ q ∈ Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b), ∀ z : Idx → ℝ,
      ∑ i : Idx, ∑ j : Idx, Ntil N q i j * z i * z j ≤ u * ∑ i : Idx, z i ^ 2) :
    ∃ P : Idx → ℝ × ℝ → ℂ, (∀ k, Poinc.IsTensorPoly m₁ m₂ (P k)) ∧
      (∀ k R, Poinc.IsTensorPoly m₁ m₂ R →
        ∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b), conj (R q) * (w (lp q) k - P k q) = 0) ∧
      ∫ x in lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), qf (N x) (w x) ≤
        (∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b),
          (qf (Ntil N q) (fun k => P k q) + nsq (rmul (Ntil N q - B) (fun k => P k q)) / τ)) +
        (u + τ) * max (a ^ 2 / M₁) (b ^ 2 / M₂) *
          ∫ x in lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), gradSq w x := by
  have hQm : MeasurableSet (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hQc : IsCompact (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) := isCompact_Icc.prod isCompact_Icc
  have hQv : Convex ℝ (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hQs : Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b) ⊆ strip := fun q hq =>
    ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hQf : volume (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) ≠ ⊤ := hQc.measure_lt_top.ne
  set Q := Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)
  choose P hPpoly hPorth hPineq using fun k : Idx =>
    Poinc.tensor_poincare h₁ h₂ hM₁ hM₂ ha hb (fun q => w (lp q) k)
      (by obtain ⟨L, hL⟩ := lipschitzOn_comp hQc hQv hw k; exact ⟨L, hL⟩)
  refine ⟨P, hPpoly, hPorth, ?_⟩
  -- bounded measurable pieces
  have hNt : ∀ i j, BM Q (fun q => Ntil N q i j) := by
    intro i j
    refine ⟨?_, exp (2 * (ξ₀ + a)) * C, ?_⟩
    · simp only [Ntil_apply]
      exact ((continuous_exp.comp (continuous_const.mul continuous_fst)).measurable.mul
        ((hNm i j).comp continuous_lp.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hQm] with q hq
      rw [Ntil_apply, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_mul (exp_le_exp.2 (by linarith [hq.1.2])) (hNb _ (mem_image_of_mem _ hq) i j)
        (abs_nonneg _) (exp_pos _).le
  have hv : ∀ k, BM Q (fun q => w (lp q) k) := fun k =>
    BM.of_continuous hQc ((continuous_apply k).comp (hw.continuous.comp continuous_lp))
  have hP : ∀ k, BM Q (fun q => P k q) := fun k => BM.of_continuous hQc (tensorPoly_continuous (hPpoly k))
  have hy : ∀ k, BM Q (fun q => w (lp q) k - P k q) := fun k => (hv k).sub (hP k)
  have hBt : ∀ i j, BM Q (fun q => (Ntil N q - B) i j) := fun i j => (hNt i j).sub (BM.const (B i j))
  have hB : ∀ i j, BM Q (fun _ : ℝ × ℝ => B i j) := fun i j => BM.const (B i j)
  have hFi : IntegrableOn (fun q => qf (Ntil N q) (w (lp q))) Q := (BM.qf hNt hv).integrableOn hQf
  have hG1i : IntegrableOn (fun q => qf (Ntil N q) (fun k => P k q) +
      nsq (rmul (Ntil N q - B) (fun k => P k q)) / τ) Q :=
    ((BM.qf hNt hP).add ((BM.nsq (BM.rmul hBt hP)).div_const τ)).integrableOn hQf
  have hHk : ∀ i, IntegrableOn (fun q => conj (rmul B (fun k => P k q) i) * (w (lp q) i - P i q)) Q :=
    fun i => ((BM.rmul hB hP i).conj.mul (hy i)).integrableOn hQf
  have hHi : IntegrableOn (fun q => ∑ i : Idx,
      (conj (rmul B (fun k => P k q) i) * (w (lp q) i - P i q)).re) Q :=
    (BM.sum fun i => ((BM.rmul hB hP i).conj.mul (hy i)).re).integrableOn hQf
  have hYi : IntegrableOn (fun q => nsq (fun k => w (lp q) k - P k q)) Q :=
    (BM.nsq hy).integrableOn hQf
  -- the pointwise step
  have hpt : ∀ q ∈ Q, qf (Ntil N q) (w (lp q)) ≤
      (qf (Ntil N q) (fun k => P k q) + nsq (rmul (Ntil N q - B) (fun k => P k q)) / τ) +
      2 * (∑ i : Idx, (conj (rmul B (fun k => P k q) i) * (w (lp q) i - P i q)).re) +
      (u + τ) * nsq (fun k => w (lp q) k - P k q) := by
    intro q hq
    have hsym : ∀ i j, Ntil N q i j = Ntil N q j i := fun i j => by
      simp only [Ntil_apply, hNs (lp q) i j]
    have hsplit : w (lp q) = (fun k => P k q) + (fun k => w (lp q) k - P k q) := by
      ext k; simp
    have h := cell_pt (B := B) hsym hτ (fun k => P k q) (fun k => w (lp q) k - P k q)
      (qf_le_of_real (hu q hq) _)
    rw [← hsplit] at h
    exact h
  -- the orthogonal cross term vanishes
  have hH0 : ∫ q in Q, ∑ i : Idx, (conj (rmul B (fun k => P k q) i) * (w (lp q) i - P i q)).re = 0 := by
    rw [integral_finsetSum _ fun i _ => ((BM.rmul hB hP i).conj.mul (hy i)).re.integrableOn hQf]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hpoly : Poinc.IsTensorPoly m₁ m₂ (fun q => rmul B (fun k => P k q) i) :=
      Poinc.IsTensorPoly.sum Finset.univ _ fun j _ => (hPpoly j).const_mul (B i j : ℂ)
    have hc := Complex.reCLM.integral_comp_comm (hHk i)
    simp only [Complex.reCLM_apply] at hc
    rw [hc, hPorth i _ hpoly, Complex.zero_re]
  -- the remainder: tensor Poincaré and the Dirichlet identity
  have hD : volume {x : Point | ¬ DifferentiableAt ℝ w x} = 0 := by
    have := hw.ae_differentiableAt (μ := (volume : Measure Point))
    rwa [ae_iff] at this
  have hbd : ∀ q ∈ Q, DifferentiableAt ℝ w (lp q) → ∀ k,
      ‖fderiv ℝ (fun q => w (lp q) k) q (1, 0)‖ ^ 2 + ‖fderiv ℝ (fun q => w (lp q) k) q (0, 1)‖ ^ 2
        ≤ exp (2 * (ξ₀ + a)) * ((K : ℝ) ^ 2 + (K : ℝ) ^ 2) := by
    intro q hq hd k
    rw [dirichlet_pt hd k]
    exact mul_le_mul (exp_le_exp.2 (by linarith [hq.1.2]))
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_partialD_le hw 0 k _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_partialD_le hw 1 k _) 2))
      (by positivity) (exp_pos _).le
  have hb1 : ∀ k, BM Q (fun q => ‖fderiv ℝ (fun q => w (lp q) k) q (1, 0)‖ ^ 2) := by
    intro k
    refine ⟨((measurable_fderiv_apply_const ℝ (fun q => w (lp q) k)
      ((1 : ℝ), (0 : ℝ))).norm.pow_const 2).aestronglyMeasurable,
      exp (2 * (ξ₀ + a)) * ((K : ℝ) ^ 2 + (K : ℝ) ^ 2), ?_⟩
    filter_upwards [ae_restrict_mem hQm, ae_lp_not_mem hQm hQs hD] with q hq hd
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := hbd q hq (not_not.1 hd) k
    linarith [sq_nonneg ‖fderiv ℝ (fun q => w (lp q) k) q (0, 1)‖]
  have hb2 : ∀ k, BM Q (fun q => ‖fderiv ℝ (fun q => w (lp q) k) q (0, 1)‖ ^ 2) := by
    intro k
    refine ⟨((measurable_fderiv_apply_const ℝ (fun q => w (lp q) k)
      ((0 : ℝ), (1 : ℝ))).norm.pow_const 2).aestronglyMeasurable,
      exp (2 * (ξ₀ + a)) * ((K : ℝ) ^ 2 + (K : ℝ) ^ 2), ?_⟩
    filter_upwards [ae_restrict_mem hQm, ae_lp_not_mem hQm hQs hD] with q hq hd
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := hbd q hq (not_not.1 hd) k
    linarith [sq_nonneg ‖fderiv ℝ (fun q => w (lp q) k) q (1, 0)‖]
  have hd1 := fun k => (hb1 k).integrableOn hQf
  have hd2 := fun k => (hb2 k).integrableOn hQf
  have hYsum : ∫ q in Q, nsq (fun k => w (lp q) k - P k q) =
      ∑ k : Idx, ∫ q in Q, ‖w (lp q) k - P k q‖ ^ 2 := by
    simp only [nsq]
    exact integral_finsetSum _ fun k _ => (hy k).normsq.integrableOn hQf
  have hYle : ∑ k : Idx, ∫ q in Q, ‖w (lp q) k - P k q‖ ^ 2 ≤
      max (a ^ 2 / M₁) (b ^ 2 / M₂) * ∫ x in lp '' Q, gradSq w x := by
    rw [← dirichlet_integral hQm hQs hw, integral_finsetSum (μ := volume.restrict Q) (f := fun k q =>
      ‖fderiv ℝ (fun q => w (lp q) k) q (1, 0)‖ ^ 2 + ‖fderiv ℝ (fun q => w (lp q) k) q (0, 1)‖ ^ 2)
      _ fun k _ => ((hb1 k).add (hb2 k)).integrableOn hQf, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [integral_add (hd1 k) (hd2 k)]
    have i1 : 0 ≤ ∫ q in Q, ‖fderiv ℝ (fun q => w (lp q) k) q (1, 0)‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have i2 : 0 ≤ ∫ q in Q, ‖fderiv ℝ (fun q => w (lp q) k) q (0, 1)‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    calc ∫ q in Q, ‖w (lp q) k - P k q‖ ^ 2
        ≤ a ^ 2 / M₁ * (∫ q in Q, ‖fderiv ℝ (fun q => w (lp q) k) q (1, 0)‖ ^ 2) +
          b ^ 2 / M₂ * ∫ q in Q, ‖fderiv ℝ (fun q => w (lp q) k) q (0, 1)‖ ^ 2 := hPineq k
      _ ≤ max (a ^ 2 / M₁) (b ^ 2 / M₂) * (∫ q in Q, ‖fderiv ℝ (fun q => w (lp q) k) q (1, 0)‖ ^ 2) +
          max (a ^ 2 / M₁) (b ^ 2 / M₂) * ∫ q in Q, ‖fderiv ℝ (fun q => w (lp q) k) q (0, 1)‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) i1)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) i2)
      _ = _ := by ring
  -- assembly
  have eL : ∫ x in lp '' Q, qf (N x) (w x) = ∫ q in Q, qf (Ntil N q) (w (lp q)) := by
    rw [integral_image_lp hQm hQs]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [Ntil, qf_smul, smul_eq_mul]
  rw [eL]
  calc ∫ q in Q, qf (Ntil N q) (w (lp q))
      ≤ ∫ q in Q, ((qf (Ntil N q) (fun k => P k q) + nsq (rmul (Ntil N q - B) (fun k => P k q)) / τ) +
          2 * (∑ i : Idx, (conj (rmul B (fun k => P k q) i) * (w (lp q) i - P i q)).re) +
          (u + τ) * nsq (fun k => w (lp q) k - P k q)) :=
        setIntegral_mono_on hFi ((hG1i.add (hHi.const_mul 2)).add (hYi.const_mul _)) hQm hpt
    _ = (∫ q in Q, (qf (Ntil N q) (fun k => P k q) + nsq (rmul (Ntil N q - B) (fun k => P k q)) / τ)) +
          2 * (∫ q in Q, ∑ i : Idx, (conj (rmul B (fun k => P k q) i) * (w (lp q) i - P i q)).re) +
          (u + τ) * ∫ q in Q, nsq (fun k => w (lp q) k - P k q) := by
        have i2 : IntegrableOn (fun q => 2 * (∑ i : Idx,
            (conj (rmul B (fun k => P k q) i) * (w (lp q) i - P i q)).re)) Q := hHi.const_mul 2
        have i12 : IntegrableOn (fun q =>
            (qf (Ntil N q) (fun k => P k q) + nsq (rmul (Ntil N q - B) (fun k => P k q)) / τ) +
            2 * (∑ i : Idx, (conj (rmul B (fun k => P k q) i) * (w (lp q) i - P i q)).re)) Q :=
          hG1i.add i2
        have i3 : IntegrableOn (fun q => (u + τ) * nsq (fun k => w (lp q) k - P k q)) Q :=
          hYi.const_mul _
        rw [integral_add i12 i3, integral_add hG1i i2, integral_const_mul, integral_const_mul]
    _ ≤ _ := by
        rw [hH0, hYsum, mul_zero, add_zero, mul_assoc]
        linarith [mul_le_mul_of_nonneg_left hYle huτ]

/-- **The cell inequality in the form of the spec**: `∫_Q ⟨P, (Ñ + (Ñ - B)²/τ) P⟩` (`B` symmetric). -/
theorem cell_ineq_spec {m₁ m₂ : ℕ} {M₁ M₂ : ℝ} (h₁ : Poinc.ProjPoincare m₁ M₁)
    (h₂ : Poinc.ProjPoincare m₂ M₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) {ξ₀ a θ₀ b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hθ₀ : -π < θ₀) (hθ₁ : θ₀ + b ≤ π) {w : Point → Idx → ℂ} {K : ℝ≥0}
    (hw : LipschitzWith K w) {N : Point → Matrix Idx Idx ℝ} (hNm : ∀ i j, Measurable fun x => N x i j)
    (hNs : ∀ x i j, N x i j = N x j i) {C : ℝ}
    (hNb : ∀ x ∈ lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), ∀ i j, |N x i j| ≤ C)
    {B : Matrix Idx Idx ℝ} (hBs : ∀ i j, B i j = B j i) {τ u : ℝ} (hτ : 0 < τ) (huτ : 0 ≤ u + τ)
    (hu : ∀ q ∈ Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b), ∀ z : Idx → ℝ,
      ∑ i : Idx, ∑ j : Idx, Ntil N q i j * z i * z j ≤ u * ∑ i : Idx, z i ^ 2) :
    ∃ P : Idx → ℝ × ℝ → ℂ, (∀ k, Poinc.IsTensorPoly m₁ m₂ (P k)) ∧
      (∀ k R, Poinc.IsTensorPoly m₁ m₂ R →
        ∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b), conj (R q) * (w (lp q) k - P k q) = 0) ∧
      ∫ x in lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), qf (N x) (w x) ≤
        (∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b),
          qf (Ntil N q + τ⁻¹ • ((Ntil N q - B) * (Ntil N q - B))) (fun k => P k q)) +
        (u + τ) * max (a ^ 2 / M₁) (b ^ 2 / M₂) *
          ∫ x in lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), gradSq w x := by
  obtain ⟨P, hP1, hP2, hP3⟩ := cell_ineq h₁ h₂ hM₁ hM₂ ha hb hθ₀ hθ₁ hw hNm hNs hNb B hτ huτ hu
  refine ⟨P, hP1, hP2, ?_⟩
  have e : ∀ q : ℝ × ℝ,
      qf (Ntil N q) (fun k => P k q) + nsq (rmul (Ntil N q - B) (fun k => P k q)) / τ =
      qf (Ntil N q + τ⁻¹ • ((Ntil N q - B) * (Ntil N q - B))) (fun k => P k q) := fun q => by
    have hs : ∀ i j, (Ntil N q - B) i j = (Ntil N q - B) j i := fun i j => by
      simp only [Matrix.sub_apply, Ntil_apply, hNs (lp q) i j, hBs i j]
    simp only [qf_add, qf_smul, qf_mul_self hs, div_eq_inv_mul]
  simp only [e] at hP3
  exact hP3

end Karman.Wake.LogPolar

#print axioms Karman.Wake.LogPolar.cell_ineq
#print axioms Karman.Wake.LogPolar.cell_ineq_spec
#print axioms Karman.Wake.LogPolar.dirichlet_integral
#print axioms Karman.Wake.LogPolar.integral_image_lp
#print axioms Karman.Wake.LogPolar.lintegral_image_lp
#print axioms Karman.Wake.LogPolar.lipschitzOn_comp
