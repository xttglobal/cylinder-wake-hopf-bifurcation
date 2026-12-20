import Karman.VKappa
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # The null Lagrangian for Lipschitz fields, and the curl identity on the trial fields

For `f g : ℝ² → ℂ` Lipschitz with compact support (∂ᵢ the a.e. derivatives `partialD`):

  ∫ conj(∂₀f) ∂₁g = ∫ conj(∂₁f) ∂₀g.                                         (`null_lagrangian`)

Hence, for a field `u` of `TestSol κ`, ∫ Σ|∂ᵢu_k|² = ∫ |curl u|² + ∫ |div u|², and with div u = 0 a.e. on Ω,
‖∇u‖₂ = ‖curl u‖₂ (the curl identity, paper.tex:2796–2803), which makes `em v = (curl v, √κ v)` an isometry
(`notes/lean/curl-identity-spec.md`).

Designs compared (one line each):
(i) rejected: mollify f and g, integrate by parts twice for smooth functions, pass to the limit (needs the
derivative of a convolution with a Lipschitz function, and L¹_loc convergence of the mollified gradients);
(ii) adopted: difference quotients. With `dq f v h x = h⁻¹ (f (x + h v) − f x)`, translation invariance of
Lebesgue measure gives the exact identity
  ∫ conj(dq f e₀ h) · dq g e₁ h = ∫ conj(dq f e₁ (−h)) · dq g e₀ (−h)                 (`dq_swap`)
(expand into four integrals P(a,b) = ∫ conj f(x+a) g(x+b), and P(a,b) = P(a−c, b−c)); both sides converge to
the two sides of the null Lagrangian by dominated convergence (a.e. limits by Rademacher, bound Lip f · Lip g,
supports in a fixed compact). No smooth function is used.
-/

noncomputable section
namespace Karman.Wake
namespace VK
open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate NNReal

/-! ## Difference quotients -/

/-- The difference quotient of `f` in direction `v` with step `h`. -/
def dq (f : Point → ℂ) (v : Point) (h : ℝ) (x : Point) : ℂ := (h⁻¹ : ℂ) * (f (x + h • v) - f x)

lemma continuous_dq {f : Point → ℂ} (hf : Continuous f) (v : Point) (h : ℝ) : Continuous (dq f v h) := by
  unfold dq
  fun_prop

lemma norm_dq_le {f : Point → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) {v : Point} (hv : ‖v‖ ≤ 1)
    (h : ℝ) (x : Point) : ‖dq f v h x‖ ≤ K := by
  unfold dq
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have h1 : ‖f (x + h • v) - f x‖ ≤ K * (|h| * ‖v‖) := by
    have := hf.norm_sub_le (x + h • v) x
    simpa [norm_smul] using this
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < |h| := abs_pos.2 hh
  calc |h|⁻¹ * ‖f (x + h • v) - f x‖ ≤ |h|⁻¹ * (K * (|h| * ‖v‖)) := by gcongr
    _ = K * ‖v‖ := by field_simp
    _ ≤ K := by
        have : (0 : ℝ) ≤ K := K.2
        nlinarith

/-- Outside the 1-thickening of the support the quotient vanishes (|h| ≤ 1, ‖v‖ ≤ 1). -/
lemma dq_eq_zero_of {f : Point → ℂ} {v : Point} (hv : ‖v‖ ≤ 1) {h : ℝ} (hh : |h| ≤ 1) {x : Point}
    (hx : x ∉ cthickening 1 (tsupport f)) : dq f v h x = 0 := by
  have h0 : x ∉ tsupport f := fun h' => hx (self_subset_cthickening _ h')
  have h1 : x + h • v ∉ tsupport f := by
    intro h'
    apply hx
    refine mem_cthickening_of_dist_le x (x + h • v) 1 _ h' ?_
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg v, abs_nonneg h]
  simp [dq, image_eq_zero_of_notMem_tsupport h0, image_eq_zero_of_notMem_tsupport h1]

/-- At a point of differentiability the quotients along any sequence `s n → 0`, `s n ≠ 0`, converge
to the directional derivative. -/
lemma tendsto_dq {f : Point → ℂ} {x : Point} (hf : DifferentiableAt ℝ f x) (v : Point) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0) :
    Tendsto (fun n => dq f v (s n) x) atTop (𝓝 (fderiv ℝ f x v)) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hφ : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa using hf.hasFDerivAt
    exact hf'.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hφ.tendsto_slope_zero
  have hs' : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hs, Eventually.of_forall fun n => hs0 n⟩
  have := hslope.comp hs'
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, dq]
  rw [← Complex.coe_smul]
  simp

/-! ## The translation identity -/

section Shift
variable {f g : Point → ℂ} (hf : Continuous f) (hg : Continuous g) (hgc : HasCompactSupport g)
include hf hg hgc

/-- `P a b = ∫ conj f(x+a) g(x+b)`. -/
private def P (f g : Point → ℂ) (a b : Point) : ℂ := ∫ x, conj (f (x + a)) * g (x + b)

omit hf hg hgc in
private lemma P_shift (a b c : Point) : P f g a b = P f g (a - c) (b - c) := by
  unfold P
  rw [← integral_add_right_eq_self (fun x => conj (f (x + (a - c))) * g (x + (b - c))) c]
  congr 1
  ext x
  simp only [add_assoc]
  congr 3 <;> abel

private lemma integrable_shift (a b : Point) :
    Integrable (fun x => conj (f (x + a)) * g (x + b)) := by
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact HasCompactSupport.mul_left (hgc.comp_homeomorph (Homeomorph.addRight b))

private lemma expand (a b : Point) :
    ∫ x, conj (f (x + a) - f x) * (g (x + b) - g x) =
      P f g a b - P f g a 0 - P f g 0 b + P f g 0 0 := by
  have e : ∀ x, conj (f (x + a) - f x) * (g (x + b) - g x) =
      conj (f (x + a)) * g (x + b) - conj (f (x + a)) * g (x + 0) -
        conj (f (x + 0)) * g (x + b) + conj (f (x + 0)) * g (x + 0) := by
    intro x; simp only [add_zero, map_sub]; ring
  simp_rw [e]
  have i1 := integrable_shift hf hg hgc a b
  have i2 := integrable_shift hf hg hgc a 0
  have i3 := integrable_shift hf hg hgc 0 b
  have i4 := integrable_shift hf hg hgc 0 0
  have e1 := integral_add ((i1.sub i2).sub i3) i4
  have e2 := integral_sub (i1.sub i2) i3
  have e3 := integral_sub i1 i2
  simp only [Pi.sub_apply] at e1 e2 e3
  rw [e1, e2, e3]
  rfl

/-- The exact identity behind the null Lagrangian. -/
lemma shift_swap (a b : Point) :
    ∫ x, conj (f (x + a) - f x) * (g (x + b) - g x) =
      ∫ x, conj (f (x + -b) - f x) * (g (x + -a) - g x) := by
  rw [expand hf hg hgc, expand hf hg hgc]
  have h1 : P f g a b = P f g (-b) (-a) := by
    rw [P_shift a b (a + b)]; congr 1 <;> abel
  have h2 : P f g a 0 = P f g 0 (-a) := by
    rw [P_shift a 0 a]; congr 1 <;> abel
  have h3 : P f g 0 b = P f g (-b) 0 := by
    rw [P_shift 0 b b]; congr 1 <;> abel
  rw [h1, h2, h3]
  ring

/-- The identity for difference quotients. -/
lemma dq_swap (v w : Point) (h : ℝ) :
    ∫ x, conj (dq f v h x) * dq g w h x = ∫ x, conj (dq f w (-h) x) * dq g v (-h) x := by
  have e1 : ∀ x, conj (dq f v h x) * dq g w h x =
      ((h : ℂ)⁻¹ * (h : ℂ)⁻¹) * (conj (f (x + h • v) - f x) * (g (x + h • w) - g x)) := by
    intro x; simp only [dq, map_mul, map_inv₀, Complex.conj_ofReal]; ring
  have e2 : ∀ x, conj (dq f w (-h) x) * dq g v (-h) x =
      ((h : ℂ)⁻¹ * (h : ℂ)⁻¹) * (conj (f (x + -(h • w)) - f x) * (g (x + -(h • v)) - g x)) := by
    intro x; simp only [dq, map_mul, map_inv₀, map_neg, Complex.conj_ofReal, neg_smul,
      Complex.ofReal_neg, inv_neg]; ring
  simp_rw [e1, e2]
  rw [integral_const_mul, integral_const_mul, shift_swap hf hg hgc]

end Shift

/-! ## Passage to the limit -/

/-- Dominated convergence for products of two difference quotients. -/
lemma tendsto_integral_dq {f g : Point → ℂ} {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f)
    (hfc : HasCompactSupport f) (hg : LipschitzWith Kg g) {v w : Point} (hv : ‖v‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hs1 : ∀ n, |s n| ≤ 1) :
    Tendsto (fun n => ∫ x, conj (dq f v (s n) x) * dq g w (s n) x) atTop
      (𝓝 (∫ x, conj (fderiv ℝ f x v) * fderiv ℝ g x w)) := by
  set K := cthickening 1 (tsupport f)
  have hK : IsCompact K := hfc.isCompact.cthickening
  have hbound : Integrable (K.indicator fun _ => (Kf * Kg : ℝ)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine tendsto_integral_of_dominated_convergence (K.indicator fun _ => (Kf * Kg : ℝ))
    (fun n => ?_) hbound (fun n => ?_) ?_
  · exact ((Complex.continuous_conj.comp (continuous_dq hf.continuous v _)).mul
      (continuous_dq hg.continuous w _)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_dq_le hf hv _ x) (norm_dq_le hg hw _ x) (norm_nonneg _) Kf.2
    · rw [indicator_of_notMem hx, dq_eq_zero_of hv (hs1 n) hx]
      simp
  · filter_upwards [hf.ae_differentiableAt, hg.ae_differentiableAt] with x hfx hgx
    exact ((Complex.continuous_conj.tendsto _).comp (tendsto_dq hfx v hs hs0)).mul
      (tendsto_dq hgx w hs hs0)

/-- **Null Lagrangian.** For Lipschitz `f`, `g` with compact support,
`∫ conj(∂₀f) ∂₁g = ∫ conj(∂₁f) ∂₀g` over the plane. -/
theorem null_lagrangian {f g : Point → ℂ} {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f)
    (hfc : HasCompactSupport f) (hg : LipschitzWith Kg g) (hgc : HasCompactSupport g) :
    ∫ x, conj (partialD 0 f x) * partialD 1 g x = ∫ x, conj (partialD 1 f x) * partialD 0 g x := by
  have ha : ∀ i : Idx, ‖axis i‖ ≤ 1 := by
    intro i; fin_cases i <;> simp [axis]
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs0 : ∀ n, s n ≠ 0 := fun n => by positivity
  have hs1 : ∀ n, |s n| ≤ 1 := fun n => by
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  have hns : Tendsto (fun n => -s n) atTop (𝓝 0) := by simpa using hs.neg
  have hns0 : ∀ n, -s n ≠ 0 := fun n => neg_ne_zero.2 (hs0 n)
  have hns1 : ∀ n, |-s n| ≤ 1 := fun n => by rw [abs_neg]; exact hs1 n
  have L := tendsto_integral_dq hf hfc hg (ha 0) (ha 1) hs hs0 hs1
  have R := tendsto_integral_dq hf hfc hg (ha 1) (ha 0) hns hns0 hns1
  have E : (fun n => ∫ x, conj (dq f (axis 0) (s n) x) * dq g (axis 1) (s n) x) =
      fun n => ∫ x, conj (dq f (axis 1) (-s n) x) * dq g (axis 0) (-s n) x := by
    ext n
    exact dq_swap hf.continuous hg.continuous hgc _ _ _
  rw [E] at L
  exact tendsto_nhds_unique L R


/-! ## The curl identity on trial fields -/

lemma LipSol.comp_lip {u : Field ℂ} (hu : LipSol u) (k : Idx) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => u x k) := by
  obtain ⟨C, hC⟩ := hu.1
  exact ⟨1 * C, (LipschitzWith.eval k).comp hC⟩

lemma LipSol.comp_cpt {u : Field ℂ} (hu : LipSol u) (k : Idx) :
    HasCompactSupport (fun x => u x k) :=
  hu.2.1.comp_left (g := fun w : Idx → ℂ => w k) rfl

lemma partialD_comp {u : Field ℂ} {x : Point} (hu : DifferentiableAt ℝ u x) (i k : Idx) :
    partialD i (fun y => u y k) x = partialD i u x k := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℂ) k).hasFDerivAt.comp x
    hu.hasFDerivAt).fderiv
  unfold partialD
  change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℂ) k) ∘ u) x (axis i) = _
  rw [h]
  rfl

/-- The null Lagrangian for two components of two trial fields. -/
lemma null_lagrangian_comp {u v : Field ℂ} (hu : LipSol u) (hv : LipSol v) (k l : Idx) :
    ∫ x, conj (partialD 0 v x k) * partialD 1 u x l =
      ∫ x, conj (partialD 1 v x k) * partialD 0 u x l := by
  obtain ⟨Kv, hKv⟩ := hv.comp_lip k
  obtain ⟨Ku, hKu⟩ := hu.comp_lip l
  have h := null_lagrangian hKv (hv.comp_cpt k) hKu (hu.comp_cpt l)
  have e1 : (fun x => conj (partialD 0 (fun y => v y k) x) * partialD 1 (fun y => u y l) x) =ᵐ[volume]
      fun x => conj (partialD 0 v x k) * partialD 1 u x l := by
    filter_upwards [hu.ae_diff, hv.ae_diff] with x hux hvx
    rw [partialD_comp hvx, partialD_comp hux]
  have e2 : (fun x => conj (partialD 1 (fun y => v y k) x) * partialD 0 (fun y => u y l) x) =ᵐ[volume]
      fun x => conj (partialD 1 v x k) * partialD 0 u x l := by
    filter_upwards [hu.ae_diff, hv.ae_diff] with x hux hvx
    rw [partialD_comp hvx, partialD_comp hux]
  rw [← integral_congr_ae e1, ← integral_congr_ae e2]
  exact h

/-- curl u = ∂₀u₁ − ∂₁u₀ and div u = ∂₀u₀ + ∂₁u₁ at a point. -/
def curlAt (u : Field ℂ) (x : Point) : ℂ := partialD 0 u x 1 - partialD 1 u x 0
def divAt (u : Field ℂ) (x : Point) : ℂ := partialD 0 u x 0 + partialD 1 u x 1

lemma integrable_prod_partialD {u v : Field ℂ} (hu : LipSol u) (hv : LipSol v) (i j k l : Idx) :
    Integrable (fun x => conj (partialD i v x k) * partialD j u x l) := by
  obtain ⟨C, hC⟩ := hv.bound_partialD
  exact (hu.integrable_partialD j l).bdd_mul
    ((Complex.continuous_conj.measurable.comp (measurable_partialD v i k)).aestronglyMeasurable)
    (ae_of_all _ fun x => by simpa using hC i k x)

/-- **Curl identity, sesquilinear, over the plane.** -/
theorem curl_identity_plane {u v : Field ℂ} (hu : LipSol u) (hv : LipSol v) :
    ∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i v x k) * partialD i u x k =
      ∫ x, (conj (curlAt v x) * curlAt u x + conj (divAt v x) * divAt u x) := by
  have I := fun i j k l => integrable_prod_partialD hu hv i j k l
  have pt : ∀ x, conj (curlAt v x) * curlAt u x + conj (divAt v x) * divAt u x =
      (∑ i : Idx, ∑ k : Idx, conj (partialD i v x k) * partialD i u x k) +
        ((conj (partialD 0 v x 0) * partialD 1 u x 1 - conj (partialD 1 v x 0) * partialD 0 u x 1) +
         (conj (partialD 1 v x 1) * partialD 0 u x 0 - conj (partialD 0 v x 1) * partialD 1 u x 0)) := by
    intro x
    simp only [curlAt, divAt, Fin.sum_univ_two, map_sub, map_add]
    ring
  simp_rw [pt]
  have hsum : Integrable (fun x => ∑ i : Idx, ∑ k : Idx, conj (partialD i v x k) * partialD i u x k) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => I i i k k
  have e1 := integral_add hsum (((I 0 1 0 1).sub (I 1 0 0 1)).add ((I 1 0 1 0).sub (I 0 1 1 0)))
  have e2 := integral_add ((I 0 1 0 1).sub (I 1 0 0 1)) ((I 1 0 1 0).sub (I 0 1 1 0))
  have e3 := integral_sub (I 0 1 0 1) (I 1 0 0 1)
  have e4 := integral_sub (I 1 0 1 0) (I 0 1 1 0)
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3 e4
  rw [e1, e2, e3, e4, null_lagrangian_comp hu hv 0 1, null_lagrangian_comp hu hv 1 0]
  simp

/-! ## From the plane to Ω -/

/-- The unit circle is Lebesgue-null. -/
lemma volume_circle : volume {x : Point | radius x = 1} = 0 := by
  have hpre : {x : Point | radius x = 1} =
      Complex.measurableEquivRealProd.symm ⁻¹' Metric.sphere (0 : ℂ) 1 := by
    ext x
    simp only [mem_setOf_eq, mem_preimage, mem_sphere_iff_norm, sub_zero, radius,
      Complex.measurableEquivRealProd_symm_apply, Complex.norm_def, Complex.normSq_apply, pow_two]
  rw [hpre, (Complex.volume_preserving_equiv_real_prod.symm).measure_preimage
    isClosed_sphere.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_sphere volume 0 1

/-- Inside the open unit disc a trial field vanishes identically, so do its derivatives. -/
lemma partialD_eq_zero_of_lt {u : Field ℂ} (hu : LipSol u) {x : Point} (hx : radius x < 1)
    (i : Idx) : partialD i u x = 0 := by
  have hopen : IsOpen {y : Point | radius y < 1} :=
    isOpen_lt (by unfold radius; fun_prop) continuous_const
  have hev : u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hu.2.2.1 y (fun h => by simp only [Ω, mem_setOf_eq] at h; linarith [show radius y < 1 from hy])
  unfold partialD
  rw [hev.fderiv_eq]
  simp

/-- A function that vanishes wherever both fields have zero derivative has the same integral over Ω
as over the plane. -/
lemma integral_dx_eq {u v : Field ℂ} (hu : LipSol u) (hv : LipSol v) (G : Point → ℂ)
    (hG : ∀ x, (∀ i, partialD i u x = 0) → (∀ i, partialD i v x = 0) → G x = 0) :
    ∫ x, G x ∂dx = ∫ x, G x := by
  rw [dx]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  have hc : ∀ᵐ x ∂(volume : Measure Point), radius x ≠ 1 := by
    rw [ae_iff]; simpa using volume_circle
  filter_upwards [hc] with x hx hxΩ
  have hlt : radius x < 1 := by
    simp only [Ω, mem_setOf_eq, not_lt] at hxΩ
    exact lt_of_le_of_ne hxΩ hx
  exact hG x (partialD_eq_zero_of_lt hu hlt) (partialD_eq_zero_of_lt hv hlt)

/-- **Curl identity on V_κ's trial fields.** The gradient part of the form equals the curl pairing
over Ω, since the divergence vanishes a.e. on Ω. -/
theorem curl_identity {u v : Field ℂ} (hu : LipSol u) (hv : LipSol v) :
    ∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i v x k) * partialD i u x k ∂dx =
      ∫ x, conj (curlAt v x) * curlAt u x ∂dx := by
  have hdiv : ∫ x, conj (divAt v x) * divAt u x ∂dx = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu.2.2.2] with x hx
    simp [divAt, hx]
  have hI : Integrable (fun x => conj (curlAt v x) * curlAt u x) dx := by
    have := ((integrable_prod_partialD hu hv 0 0 1 1).sub (integrable_prod_partialD hu hv 0 1 1 0)).sub
      ((integrable_prod_partialD hu hv 1 0 0 1).sub (integrable_prod_partialD hu hv 1 1 0 0))
    refine (this.restrict).congr (ae_of_all _ fun x => ?_)
    simp only [curlAt, map_sub, Pi.sub_apply]; ring
  have hJ : Integrable (fun x => conj (divAt v x) * divAt u x) dx := by
    have := ((integrable_prod_partialD hu hv 0 0 0 0).add (integrable_prod_partialD hu hv 0 1 0 1)).add
      ((integrable_prod_partialD hu hv 1 0 1 0).add (integrable_prod_partialD hu hv 1 1 1 1))
    refine (this.restrict).congr (ae_of_all _ fun x => ?_)
    simp only [divAt, map_add, Pi.add_apply]; ring
  have key := curl_identity_plane hu hv
  have hL := integral_dx_eq hu hv
    (fun x => ∑ i : Idx, ∑ k : Idx, conj (partialD i v x k) * partialD i u x k)
    (fun x h0 h1 => by simp [h0, h1])
  have hR := integral_dx_eq hu hv
    (fun x => conj (curlAt v x) * curlAt u x + conj (divAt v x) * divAt u x)
    (fun x h0 h1 => by simp [curlAt, divAt, h0, h1])
  rw [hL, key, ← hR]
  rw [integral_add hI hJ, hdiv, add_zero]

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.dq_swap
#print axioms Karman.Wake.VK.null_lagrangian
#print axioms Karman.Wake.VK.curl_identity_plane
#print axioms Karman.Wake.VK.curl_identity
