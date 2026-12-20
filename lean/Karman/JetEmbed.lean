import Karman.TransportMap
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# The jet embedding into V_κ

For a jet `v : Jet ℂ` that is approximable in H¹ by test fields (`H1Approx v`: `v.u` and the
`v.d i` lie in L²(Ω), and test fields φ approximate `v.u` and each `v.d i` by `φ` and `∂ᵢφ` in
L²), `jetV κ v : Vκ κ` is the limit in V_κ of the trial fields `toVκ κ φₙ` of any approximating
sequence; it is `0` when `H1Approx v` fails.

Design. The data map `x ↦ (γ κ x, ι κ x)` is bounded below on V_κ
(`‖x‖² = ‖γ x‖² + κ ‖ι x‖²`, from `gradOp_add_massOp`), so its range is closed. The L² data
`(∇v, v)` of an `H1Approx` jet lies in the closure of the range, hence in the range, and `jetV κ v`
is the (unique) preimage. That every approximating sequence converges to it (`tendsto_jetV`) is
then a norm estimate, and the transport image `β` is identified by continuity.
-/

namespace Karman.Wake
namespace VK
open MeasureTheory Set Filter Function UniformSpace
open scoped Topology ContDiff ComplexConjugate NNReal ENNReal

noncomputable section

/-! ## Test fields are trial fields -/

/-- A test field (smooth, compact support in Ω, solenoidal) is a Lipschitz trial field. -/
lemma lipSol_of_test {f : Field ℂ} (hf : Test f) : LipSol f :=
  ⟨ContDiff.lipschitzWith_of_hasCompactSupport hf.2.1 hf.1 (by simp), hf.2.1,
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hf.2.2.1 h), ae_of_all _ hf.2.2.2⟩

lemma memLp_test {f : Field ℂ} (hf : Test f) : MemLp f 2 dx :=
  (hf.1.continuous.memLp_of_hasCompactSupport (μ := volume) hf.2.1).restrict Ω

lemma memLp_partialD_test {f : Field ℂ} (hf : Test f) (i : Idx) : MemLp (partialD i f) 2 dx := by
  have hc : Continuous (partialD i f) :=
    (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (partialD i f) :=
    (hf.2.1.fderiv (𝕜 := ℝ)).mono fun x hx h => hx (by simp [partialD, h])
  exact (hc.memLp_of_hasCompactSupport (μ := volume) hs).restrict Ω

/-! ## Pointwise comparisons of sup and Euclidean norms -/

lemma norm_le_norm_vec (f : Field ℂ) (x : Point) : ‖f x‖ ≤ ‖vec f x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
    simpa using PiLp.norm_apply_le (vec f x) k

lemma norm_vec_le (f : Field ℂ) (x : Point) : ‖vec f x‖ ≤ 2 * ‖f x‖ := by
  have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (f x) 0) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (f x) 1) 2
  have hsq : ‖vec f x‖ ^ 2 ≤ (2 * ‖f x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [vec_apply]
    nlinarith [sq_nonneg ‖f x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- A vector of `EuclideanSpace ℂ (Idx × Idx)` whose rows are bounded by `r0`, `r1`. -/
lemma norm_grid_le (z : EuclideanSpace ℂ (Idx × Idx)) {r0 r1 : ℝ} (h0 : ∀ k, ‖z (0, k)‖ ≤ r0)
    (h1 : ∀ k, ‖z (1, k)‖ ≤ r1) : ‖z‖ ≤ 2 * r0 + 2 * r1 := by
  have p0 : 0 ≤ r0 := (norm_nonneg _).trans (h0 0)
  have p1 : 0 ≤ r1 := (norm_nonneg _).trans (h1 0)
  have a00 := pow_le_pow_left₀ (norm_nonneg _) (h0 0) 2
  have a01 := pow_le_pow_left₀ (norm_nonneg _) (h0 1) 2
  have a10 := pow_le_pow_left₀ (norm_nonneg _) (h1 0) 2
  have a11 := pow_le_pow_left₀ (norm_nonneg _) (h1 1) 2
  have hsq : ‖z‖ ^ 2 ≤ (2 * r0 + 2 * r1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    nlinarith [mul_nonneg p0 p1]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

lemma norm_bvec_le {b : Point → Idx → ℝ} {B : ℝ} (hB : ∀ x k, |b x k| ≤ B) (f : Field ℂ)
    (x : Point) : ‖bvec b f x‖ ≤ 6 * B * ‖f x‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x 0)
  have h1 := bvec_sq_le hB f x
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_vec_le f x) 2
  have hsq : ‖bvec b f x‖ ^ 2 ≤ (6 * B * ‖f x‖) ^ 2 := by
    have : 8 * B ^ 2 * ‖vec f x‖ ^ 2 ≤ 8 * B ^ 2 * (2 * ‖f x‖) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith [sq_nonneg (B * ‖f x‖)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-! ## L² estimates -/

lemma eLpNorm_le_ofReal {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Point → E} {g : Point → F} {c : ℝ} (hc : 0 ≤ c) (hg : MemLp g 2 dx)
    (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖) : eLpNorm f 2 dx ≤ ENNReal.ofReal (c * lpNorm g 2 dx) := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ h) 2).trans (le_of_eq ?_)
  rw [← ofReal_lpNorm hg, ← ENNReal.ofReal_mul hc]

lemma norm_toLp_le_of {E : Type} [NormedAddCommGroup E] {f : Point → E} (hf : MemLp f 2 dx)
    {a : ℝ} (ha : 0 ≤ a) (h : eLpNorm f 2 dx ≤ ENNReal.ofReal a) : ‖hf.toLp f‖ ≤ a := by
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal ha h

lemma norm_toLp_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : Point → E}
    (hf : MemLp f 2 dx) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂dx := by
  have h : inner ℂ (hf.toLp f) (hf.toLp f) = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂dx := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    simp
  rw [inner_self_eq_norm_sq_to_K, integral_complex_ofReal] at h
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)

/-! ## The jet's L² data -/

/-- H¹-approximable jets: `v.u`, `v.d i` in L²(Ω), approximated in L² by `φ`, `∂ᵢφ`, φ a test field. -/
def H1Approx (v : Jet ℂ) : Prop :=
  MemLp v.u 2 dx ∧ (∀ i, MemLp (v.d i) 2 dx) ∧ ∀ ε > 0, ∃ φ : Field ℂ, Test φ ∧
    (∀ i, lpNorm (v.d i - partialD i φ) 2 dx < ε) ∧ lpNorm (v.u - φ) 2 dx < ε

/-- The jet's gradient `(v.d i x k)_{(i,k)}` as a function into `EuclideanSpace ℂ (Idx × Idx)`. -/
def jgvec (v : Jet ℂ) (x : Point) : EuclideanSpace ℂ (Idx × Idx) :=
  WithLp.toLp 2 (fun p : Idx × Idx => v.d p.1 x p.2)

@[simp] lemma jgvec_apply (v : Jet ℂ) (x : Point) (p : Idx × Idx) :
    jgvec v x p = v.d p.1 x p.2 := rfl

lemma memLp_vec_of {f : Field ℂ} (hf : MemLp f 2 dx) : MemLp (vec f) 2 dx := by
  refine MemLp.of_le (hf.const_smul (2 : ℝ))
    ((PiLp.continuous_toLp (p := 2) (β := fun _ : Idx => ℂ)).comp_aestronglyMeasurable hf.1)
    (ae_of_all _ fun x => ?_)
  rw [Pi.smul_apply, norm_smul, Real.norm_two]
  exact norm_vec_le f x

lemma memLp_jgvec {v : Jet ℂ} (hd : ∀ i, MemLp (v.d i) 2 dx) : MemLp (jgvec v) 2 dx := by
  have hm : AEMeasurable (fun x => fun p : Idx × Idx => v.d p.1 x p.2) dx :=
    aemeasurable_pi_lambda _ fun p =>
      (measurable_pi_apply p.2).comp_aemeasurable (hd p.1).1.aemeasurable
  have hs : AEStronglyMeasurable (jgvec v) dx :=
    ((PiLp.continuous_toLp (p := 2) (β := fun _ : Idx × Idx => ℂ)).measurable.comp_aemeasurable
      hm).aestronglyMeasurable
  refine MemLp.of_le (((hd 0).norm.add (hd 1).norm).const_mul 2) hs (ae_of_all _ fun x => ?_)
  have hn : 0 ≤ 2 * (‖v.d 0 x‖ + ‖v.d 1 x‖) := by positivity
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg hn, mul_add]
  exact norm_grid_le _ (fun k => norm_le_pi_norm (v.d 0 x) k)
    (fun k => norm_le_pi_norm (v.d 1 x) k)

lemma memLp_bvec_of {b : Point → Idx → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ x k, |b x k| ≤ B)
    {f : Field ℂ} (hf : MemLp f 2 dx) : MemLp (bvec b f) 2 dx := by
  have hfm : ∀ k, AEMeasurable (fun x => f x k) dx := fun k =>
    (measurable_pi_apply k).comp_aemeasurable hf.1.aemeasurable
  have hm : AEMeasurable (fun x => fun p : Idx × Idx =>
      (b x p.1 : ℂ) * f x p.2 + f x p.1 * (b x p.2 : ℂ)) dx :=
    aemeasurable_pi_lambda _ fun p =>
      ((Complex.measurable_ofReal.comp ((measurable_pi_apply p.1).comp hb)).aemeasurable.mul
        (hfm p.2)).add
      ((hfm p.1).mul (Complex.measurable_ofReal.comp ((measurable_pi_apply p.2).comp hb)).aemeasurable)
  have hs : AEStronglyMeasurable (bvec b f) dx :=
    ((PiLp.continuous_toLp (p := 2) (β := fun _ : Idx × Idx => ℂ)).measurable.comp_aemeasurable
      hm).aestronglyMeasurable
  refine MemLp.of_le (hf.const_smul (6 * B)) hs (ae_of_all _ fun x => ?_)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x 0)
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact norm_bvec_le hB f x

/-- The class of `x ↦ (v.d i x k)_{(i,k)}` in `Grad`. -/
def gradL {v : Jet ℂ} (hv : H1Approx v) : Grad := (memLp_jgvec hv.2.1).toLp _

/-- The class of `x ↦ v.u x` in `Mass`. -/
def massL {v : Jet ℂ} (hv : H1Approx v) : Mass := (memLp_vec_of hv.1).toLp _

/-- The class of `x ↦ (b_i v_k + v_i b_k)_{(i,k)}` (`bvec b v.u`) in `Grad`. -/
def transL (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    {v : Jet ℂ} (hv : H1Approx v) : Grad := (memLp_bvec_of hb hB hv.1).toLp _

lemma coeFn_gradL {v : Jet ℂ} (hv : H1Approx v) : (gradL hv : Point → _) =ᵐ[dx] jgvec v :=
  MemLp.coeFn_toLp _

lemma coeFn_massL {v : Jet ℂ} (hv : H1Approx v) : (massL hv : Point → _) =ᵐ[dx] vec v.u :=
  MemLp.coeFn_toLp _

lemma coeFn_transL (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    {v : Jet ℂ} (hv : H1Approx v) : (transL b hb B hB hv : Point → _) =ᵐ[dx] bvec b v.u :=
  MemLp.coeFn_toLp _

section Distances
variable (κ : ℝ) [Fact (0 < κ)] {v : Jet ℂ} {φ : Field ℂ}

theorem norm_gradL_sub_le (hv : H1Approx v) (hφ : Test φ) :
    ‖gradL hv - γ₀ κ (TestSol.mk κ φ (lipSol_of_test hφ))‖ ≤
      2 * lpNorm (v.d 0 - partialD 0 φ) 2 dx + 2 * lpNorm (v.d 1 - partialD 1 φ) 2 dx := by
  have hr : ∀ i, MemLp (v.d i - partialD i φ) 2 dx := fun i =>
    (hv.2.1 i).sub (memLp_partialD_test hφ i)
  have n0 : 0 ≤ lpNorm (v.d 0 - partialD 0 φ) 2 dx := lpNorm_nonneg
  have n1 : 0 ≤ lpNorm (v.d 1 - partialD 1 φ) 2 dx := lpNorm_nonneg
  rw [γ₀_apply]
  change ‖(memLp_jgvec hv.2.1).toLp _ - (memLp_gvec (lipSol_of_test hφ)).toLp _‖ ≤ _
  rw [← MemLp.toLp_sub]
  refine norm_toLp_le_of _ (by linarith) ?_
  have hpt : ∀ x, ‖(jgvec v - gvec φ) x‖ ≤
      2 * ‖(v.d 0 - partialD 0 φ) x‖ + 2 * ‖(v.d 1 - partialD 1 φ) x‖ := fun x =>
    norm_grid_le _ (fun k => by simpa using norm_le_pi_norm ((v.d 0 - partialD 0 φ) x) k)
      (fun k => by simpa using norm_le_pi_norm ((v.d 1 - partialD 1 φ) x) k)
  calc eLpNorm (jgvec v - gvec φ) 2 dx
      ≤ eLpNorm (fun x => 2 * ‖(v.d 0 - partialD 0 φ) x‖ + 2 * ‖(v.d 1 - partialD 1 φ) x‖) 2 dx :=
        eLpNorm_mono_real hpt
    _ ≤ eLpNorm (fun x => 2 * ‖(v.d 0 - partialD 0 φ) x‖) 2 dx +
          eLpNorm (fun x => 2 * ‖(v.d 1 - partialD 1 φ) x‖) 2 dx :=
        eLpNorm_add_le ((hr 0).1.norm.const_mul 2) ((hr 1).1.norm.const_mul 2) (by norm_num)
    _ ≤ ENNReal.ofReal (2 * lpNorm (v.d 0 - partialD 0 φ) 2 dx) +
          ENNReal.ofReal (2 * lpNorm (v.d 1 - partialD 1 φ) 2 dx) := by
        gcongr
        · exact eLpNorm_le_ofReal (by norm_num) (hr 0) fun x => by
            rw [Real.norm_of_nonneg (by positivity)]
        · exact eLpNorm_le_ofReal (by norm_num) (hr 1) fun x => by
            rw [Real.norm_of_nonneg (by positivity)]
    _ = _ := (ENNReal.ofReal_add (by linarith) (by linarith)).symm

theorem norm_massL_sub_le (hv : H1Approx v) (hφ : Test φ) :
    ‖massL hv - ι₀ κ (TestSol.mk κ φ (lipSol_of_test hφ))‖ ≤ 2 * lpNorm (v.u - φ) 2 dx := by
  have n : 0 ≤ lpNorm (v.u - φ) 2 dx := lpNorm_nonneg
  rw [ι₀_apply]
  change ‖(memLp_vec_of hv.1).toLp _ - (memLp_vec (lipSol_of_test hφ)).toLp _‖ ≤ _
  rw [← MemLp.toLp_sub]
  refine norm_toLp_le_of _ (by linarith)
    (eLpNorm_le_ofReal (by norm_num) (hv.1.sub (memLp_test hφ)) fun x => ?_)
  have e : (vec v.u - vec φ) x = vec (v.u - φ) x := by
    ext k; simp
  rw [e]
  exact norm_vec_le _ x

theorem norm_transL_sub_le (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ)
    (hB : ∀ x k, |b x k| ≤ B) (hv : H1Approx v) (hφ : Test φ) :
    ‖transL b hb B hB hv - β₀ κ b hb B hB (TestSol.mk κ φ (lipSol_of_test hφ))‖ ≤
      6 * B * lpNorm (v.u - φ) 2 dx := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have n : 0 ≤ lpNorm (v.u - φ) 2 dx := lpNorm_nonneg
  rw [β₀_apply]
  change ‖(memLp_bvec_of hb hB hv.1).toLp _ - (memLp_bvec hb hB (lipSol_of_test hφ)).toLp _‖ ≤ _
  rw [← MemLp.toLp_sub]
  refine norm_toLp_le_of _ (mul_nonneg (by linarith) n)
    (eLpNorm_le_ofReal (by linarith) (hv.1.sub (memLp_test hφ)) fun x => ?_)
  have e : (bvec b v.u - bvec b φ) x = bvec b (v.u - φ) x := by
    ext p; simp only [PiLp.sub_apply, Pi.sub_apply, bvec_apply]; ring
  rw [e]
  exact norm_bvec_le hB _ x

end Distances

/-! ## The data map is bounded below -/

section Embed
variable (κ : ℝ) [hκ : Fact (0 < κ)]

/-- ‖x‖² = ‖γ x‖² + κ ‖ι x‖² on V_κ. -/
theorem norm_sq_split (x : Vκ κ) : ‖x‖ ^ 2 = ‖γ κ x‖ ^ 2 + κ * ‖ι κ x‖ ^ 2 := by
  have h := congrArg (fun T : Vκ κ →L[ℂ] Vκ κ => inner ℂ x (T x)) (gradOp_add_massOp κ)
  simp only [add_apply, smul_apply, inner_add_right,
    inner_smul_right, inner_gradOp, inner_massOp, ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h.symm

theorem norm_le_split (x : Vκ κ) : ‖x‖ ≤ ‖γ κ x‖ + Real.sqrt κ * ‖ι κ x‖ := by
  have hs := Real.sq_sqrt hκ.out.le
  have h0 : 0 ≤ Real.sqrt κ * ‖ι κ x‖ := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_sq_split κ x]
  nlinarith [mul_nonneg (norm_nonneg (γ κ x)) h0]

/-- Two elements of V_κ with the same gradient and mass data are equal. -/
theorem eq_of_data {x y : Vκ κ} (hγ : γ κ x = γ κ y) (hι : ι κ x = ι κ y) : x = y := by
  have h := norm_le_split κ (x - y)
  rw [map_sub, map_sub, hγ, hι, sub_self, sub_self, norm_zero, norm_zero, mul_zero,
    add_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- The data map x ↦ (γ x, ι x). -/
def dataMap : Vκ κ →L[ℂ] Grad × Mass := (γ κ).prod (ι κ)

theorem antilipschitz_dataMap :
    AntilipschitzWith ⟨1 + Real.sqrt κ, by positivity⟩ (dataMap κ) := by
  refine ContinuousLinearMap.antilipschitz_of_bound _ fun x => ?_
  have h1 : ‖γ κ x‖ ≤ ‖dataMap κ x‖ := le_max_left _ _
  have h2 : ‖ι κ x‖ ≤ ‖dataMap κ x‖ := le_max_right _ _
  have hs : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg _
  refine (norm_le_split κ x).trans ?_
  change _ ≤ (1 + Real.sqrt κ) * _
  nlinarith [mul_le_mul_of_nonneg_left h2 hs]

/-- Every H¹-approximable jet has data in the range of the data map. -/
theorem exists_data {v : Jet ℂ} (hv : H1Approx v) :
    ∃ x : Vκ κ, γ κ x = gradL hv ∧ ι κ x = massL hv := by
  have hcl : IsClosed (range (dataMap κ)) :=
    (antilipschitz_dataMap κ).isClosed_range (dataMap κ).uniformContinuous
  have hmem : (gradL hv, massL hv) ∈ closure (range (dataMap κ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨φ, hφ, hd, hu⟩ := hv.2.2 (ε / 4) (by positivity)
    refine ⟨dataMap κ (toVκ κ (TestSol.mk κ φ (lipSol_of_test hφ))), ⟨_, rfl⟩, ?_⟩
    have g := norm_gradL_sub_le κ hv hφ
    have m := norm_massL_sub_le κ hv hφ
    have d0 := hd 0
    have d1 := hd 1
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    change max ‖gradL hv - γ κ (toVκ κ _)‖ ‖massL hv - ι κ (toVκ κ _)‖ < ε
    rw [γ_toVκ, ι_toVκ]
    exact max_lt (by linarith) (by linarith)
  rw [hcl.closure_eq] at hmem
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩

/-! ## The jet embedding -/

open Classical in
/-- `jetV κ v`: the element of V_κ with gradient data `∇v` and mass data `v` when `H1Approx v`
(the limit of the approximating trial fields, `tendsto_jetV`); `0` otherwise. -/
def jetV (v : Jet ℂ) : Vκ κ :=
  if hv : H1Approx v then Classical.choose (exists_data κ hv) else 0

theorem jetV_of_not {v : Jet ℂ} (hv : ¬ H1Approx v) : jetV κ v = 0 := dif_neg hv

theorem γ_jetV {v : Jet ℂ} (hv : H1Approx v) : γ κ (jetV κ v) = gradL hv := by
  rw [jetV, dif_pos hv]
  exact (Classical.choose_spec (exists_data κ hv)).1

theorem ι_jetV {v : Jet ℂ} (hv : H1Approx v) : ι κ (jetV κ v) = massL hv := by
  rw [jetV, dif_pos hv]
  exact (Classical.choose_spec (exists_data κ hv)).2

/-- The V_κ distance from a test field to `jetV κ v` is bounded by the H¹ approximation errors. -/
theorem norm_toVκ_sub_jetV_le {v : Jet ℂ} (hv : H1Approx v) {φ : Field ℂ} (hφ : Test φ) :
    ‖toVκ κ (TestSol.mk κ φ (lipSol_of_test hφ)) - jetV κ v‖ ≤
      2 * lpNorm (v.d 0 - partialD 0 φ) 2 dx + 2 * lpNorm (v.d 1 - partialD 1 φ) 2 dx +
        Real.sqrt κ * (2 * lpNorm (v.u - φ) 2 dx) := by
  refine (norm_le_split κ _).trans ?_
  rw [map_sub, map_sub, γ_toVκ, ι_toVκ, γ_jetV κ hv, ι_jetV κ hv, norm_sub_rev,
    norm_sub_rev (ι₀ κ _)]
  exact add_le_add (norm_gradL_sub_le κ hv hφ)
    (mul_le_mul_of_nonneg_left (norm_massL_sub_le κ hv hφ) (Real.sqrt_nonneg _))

/-- Target 1. Every H¹-approximating sequence of test fields converges in V_κ to `jetV κ v`
(so the approximants are Cauchy and the limit does not depend on the sequence). -/
theorem tendsto_jetV {v : Jet ℂ} (hv : H1Approx v) {φ : ℕ → Field ℂ} (hφ : ∀ n, Test (φ n))
    (hd : ∀ i, Tendsto (fun n => lpNorm (v.d i - partialD i (φ n)) 2 dx) atTop (𝓝 0))
    (hu : Tendsto (fun n => lpNorm (v.u - φ n) 2 dx) atTop (𝓝 0)) :
    Tendsto (fun n => toVκ κ (TestSol.mk κ (φ n) (lipSol_of_test (hφ n)))) atTop
      (𝓝 (jetV κ v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n => 2 * lpNorm (v.d 0 - partialD 0 (φ n)) 2 dx +
      2 * lpNorm (v.d 1 - partialD 1 (φ n)) 2 dx +
        Real.sqrt κ * (2 * lpNorm (v.u - φ n) 2 dx)) atTop (𝓝 0) := by
    have := (((hd 0).const_mul 2).add ((hd 1).const_mul 2)).add
      ((hu.const_mul 2).const_mul (Real.sqrt κ))
    simpa using this
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => norm_toVκ_sub_jetV_le κ hv (hφ n)) hb

theorem cauchySeq_approx {v : Jet ℂ} (hv : H1Approx v) {φ : ℕ → Field ℂ} (hφ : ∀ n, Test (φ n))
    (hd : ∀ i, Tendsto (fun n => lpNorm (v.d i - partialD i (φ n)) 2 dx) atTop (𝓝 0))
    (hu : Tendsto (fun n => lpNorm (v.u - φ n) 2 dx) atTop (𝓝 0)) :
    CauchySeq (fun n => toVκ κ (TestSol.mk κ (φ n) (lipSol_of_test (hφ n)))) :=
  (tendsto_jetV κ hv hφ hd hu).cauchySeq

/-- An approximating sequence exists for every H¹-approximable jet. -/
theorem exists_approx_seq {v : Jet ℂ} (hv : H1Approx v) :
    ∃ φ : ℕ → Field ℂ, (∀ n, Test (φ n)) ∧
      (∀ i, Tendsto (fun n => lpNorm (v.d i - partialD i (φ n)) 2 dx) atTop (𝓝 0)) ∧
      Tendsto (fun n => lpNorm (v.u - φ n) 2 dx) atTop (𝓝 0) := by
  choose φ hφ hd hu using fun n : ℕ => hv.2.2 (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  exact ⟨φ, hφ, fun i => squeeze_zero (fun n => lpNorm_nonneg) (fun n => (hd n i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat,
    squeeze_zero (fun n => lpNorm_nonneg) (fun n => (hu n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-! ## Target 2: images under γ, ι, β -/

/-- Target 2 (transport). For b measurable and bounded, `β (jetV v)` is the class of `bvec b v.u`. -/
theorem β_jetV (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    {v : Jet ℂ} (hv : H1Approx v) : β κ b hb B hB (jetV κ v) = transL b hb B hB hv := by
  obtain ⟨φ, hφ, hd, hu⟩ := exists_approx_seq hv
  have h1 := ((β κ b hb B hB).continuous.tendsto _).comp (tendsto_jetV κ hv hφ hd hu)
  have h2 : Tendsto (fun n => β κ b hb B hB (toVκ κ (TestSol.mk κ (φ n) (lipSol_of_test (hφ n)))))
      atTop (𝓝 (transL b hb B hB hv)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
    have hb' : Tendsto (fun n => 6 * B * lpNorm (v.u - φ n) 2 dx) atTop (𝓝 0) := by
      simpa using hu.const_mul (6 * B)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb'
    rw [β_toVκ, norm_sub_rev]
    exact norm_transL_sub_le κ b hb B hB hv (hφ n)
  exact tendsto_nhds_unique h1 h2

/-- Target 2 (gradient), with the class unfolded: `γ (jetV v)` is a.e. `x ↦ (v.d i x k)_{(i,k)}`. -/
theorem coeFn_γ_jetV {v : Jet ℂ} (hv : H1Approx v) :
    (γ κ (jetV κ v) : Point → EuclideanSpace ℂ (Idx × Idx)) =ᵐ[dx] jgvec v := by
  rw [γ_jetV κ hv]; exact coeFn_gradL hv

/-- Target 2 (mass): `ι (jetV v)` is a.e. `x ↦ v.u x`. -/
theorem coeFn_ι_jetV {v : Jet ℂ} (hv : H1Approx v) :
    (ι κ (jetV κ v) : Point → EuclideanSpace ℂ Idx) =ᵐ[dx] vec v.u := by
  rw [ι_jetV κ hv]; exact coeFn_massL hv

/-- Target 2 (transport): `β b (jetV v)` is a.e. `bvec b v.u`. -/
theorem coeFn_β_jetV (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    {v : Jet ℂ} (hv : H1Approx v) :
    (β κ b hb B hB (jetV κ v) : Point → EuclideanSpace ℂ (Idx × Idx)) =ᵐ[dx] bvec b v.u := by
  rw [β_jetV κ b hb B hB hv]; exact coeFn_transL b hb B hB hv

/-! ## Target 3: the norm -/

theorem norm_jetV_sq {v : Jet ℂ} (hv : H1Approx v) :
    ‖jetV κ v‖ ^ 2 = ∫ x, (∑ i : Idx, ∑ k : Idx, ‖v.d i x k‖ ^ 2 +
      κ * ∑ k : Idx, ‖v.u x k‖ ^ 2) ∂dx := by
  have hG : Integrable (fun x => ‖jgvec v x‖ ^ 2) dx :=
    (memLp_jgvec hv.2.1).integrable_norm_pow (by norm_num)
  have hM : Integrable (fun x => ‖vec v.u x‖ ^ 2) dx :=
    (memLp_vec_of hv.1).integrable_norm_pow (by norm_num)
  have eG : ∀ x, ‖jgvec v x‖ ^ 2 = ∑ i : Idx, ∑ k : Idx, ‖v.d i x k‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; rfl
  have eM : ∀ x, ‖vec v.u x‖ ^ 2 = ∑ k : Idx, ‖v.u x k‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [norm_sq_split κ, γ_jetV κ hv, ι_jetV κ hv, gradL, massL, norm_toLp_sq, norm_toLp_sq,
    ← integral_const_mul, ← integral_add hG (hM.const_mul κ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [eG, eM]

/-- Target 3: ‖v.u‖_{L²} ≤ ‖jetV κ v‖ / √κ. -/
theorem lpNorm_le_jetV {v : Jet ℂ} (hv : H1Approx v) :
    lpNorm v.u 2 dx ≤ ‖jetV κ v‖ / Real.sqrt κ := by
  refine le_trans ?_ (norm_ι_le κ (jetV κ v))
  rw [ι_jetV κ hv, massL, Lp.norm_toLp, ← toReal_eLpNorm hv.1.1]
  exact ENNReal.toReal_mono (memLp_vec_of hv.1).eLpNorm_ne_top
    (eLpNorm_mono fun x => norm_le_norm_vec v.u x)

/-- Target 3: `jetV κ v = 0` forces `v.u = 0` a.e. on Ω. -/
theorem u_ae_zero_of_jetV {v : Jet ℂ} (hv : H1Approx v) (h : jetV κ v = 0) : v.u =ᵐ[dx] 0 := by
  have h1 := lpNorm_le_jetV κ hv
  rw [h, norm_zero, zero_div] at h1
  exact (lpNorm_eq_zero hv.1 two_ne_zero).1 (le_antisymm h1 lpNorm_nonneg)

/-! ## Target 4: linearity on H¹-approximable jets -/

/-- Target 4, stated for the fields (`Jet` has no module structure): if `z.u = a • v.u + w.u` and
`z.d i = a • v.d i + w.d i`, all three jets H¹-approximable, then `jetV z = a • jetV v + jetV w`. -/
theorem jetV_lin {v w z : Jet ℂ} (a : ℂ) (hv : H1Approx v) (hw : H1Approx w) (hz : H1Approx z)
    (hu : z.u = a • v.u + w.u) (hd : ∀ i, z.d i = a • v.d i + w.d i) :
    jetV κ z = a • jetV κ v + jetV κ w := by
  refine eq_of_data κ ?_ ?_
  · rw [map_add, map_smul, γ_jetV κ hv, γ_jetV κ hw, γ_jetV κ hz, gradL, gradL, gradL,
      ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
    ext p
    simp [hd]
  · rw [map_add, map_smul, ι_jetV κ hv, ι_jetV κ hw, ι_jetV κ hz, massL, massL, massL,
      ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
    ext k
    simp [hu]

/-! ## Target 5: test fields, and the control -/

/-- The jet (φ, ∂φ, ∂∂φ) of a field. -/
def testJet (φ : Field ℂ) : Jet ℂ := ⟨φ, fun i => partialD i φ, fun i j => partialD i (partialD j φ)⟩

theorem h1Approx_testJet {φ : Field ℂ} (hφ : Test φ) : H1Approx (testJet φ) :=
  ⟨memLp_test hφ, memLp_partialD_test hφ, fun ε hε => ⟨φ, hφ,
    fun i => by simpa [testJet, lpNorm_zero] using hε, by simpa [testJet, lpNorm_zero] using hε⟩⟩

/-- On a test field, `jetV` is the trial field itself. -/
theorem jetV_testJet {φ : Field ℂ} (hφ : Test φ) :
    jetV κ (testJet φ) = toVκ κ (TestSol.mk κ φ (lipSol_of_test hφ)) := by
  have h := norm_toVκ_sub_jetV_le κ (h1Approx_testJet hφ) hφ
  simp only [testJet, sub_self, lpNorm_zero, mul_zero, add_zero] at h
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm

lemma partialD_ψ_smooth (i : Idx) : ContDiff ℝ ∞ fun x => partialD i ψ x :=
  ((bump.contDiff (n := ⊤)).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma curlField_smooth : ContDiff ℝ ∞ curlField := by
  refine contDiff_pi.2 fun k => Complex.ofRealCLM.contDiff.comp ?_
  show ContDiff ℝ ∞ (curlComp k)
  unfold curlComp
  by_cases hk : k = 0
  · rw [if_pos hk]; exact partialD_ψ_smooth 1
  · rw [if_neg hk]; exact (partialD_ψ_smooth 0).neg

theorem test_curlField : Test curlField := by
  have hsub : tsupport curlField ⊆ Ω := tsupport_curlField.trans
    ((bump.tsupport_eq).le.trans ball_sub_Ω)
  have hcs : HasCompactSupport curlField :=
    IsCompact.of_isClosed_subset bump.hasCompactSupport (isClosed_tsupport _) tsupport_curlField
  exact ⟨curlField_smooth, hcs, hsub, curlField_div⟩

/-- Target 5. `jetV κ` of the bump field's jet is the trial field `curlElem κ`. -/
theorem jetV_curlField : jetV κ (testJet curlField) = toVκ κ (curlElem κ) :=
  jetV_testJet κ test_curlField

/-- Control: `jetV κ` of the bump field's jet is not the junk value 0. -/
theorem jetV_curlField_ne_zero : jetV κ (testJet curlField) ≠ 0 := by
  rw [jetV_curlField]; exact curlElem_ne_zero κ

end Embed

end

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.tendsto_jetV
#print axioms Karman.Wake.VK.β_jetV
#print axioms Karman.Wake.VK.norm_jetV_sq
#print axioms Karman.Wake.VK.lpNorm_le_jetV
#print axioms Karman.Wake.VK.u_ae_zero_of_jetV
#print axioms Karman.Wake.VK.jetV_lin
#print axioms Karman.Wake.VK.jetV_curlField_ne_zero
#print axioms Karman.Wake.VK.γ_jetV
#print axioms Karman.Wake.VK.ι_jetV
#print axioms Karman.Wake.VK.coeFn_γ_jetV
#print axioms Karman.Wake.VK.coeFn_ι_jetV
#print axioms Karman.Wake.VK.coeFn_β_jetV
#print axioms Karman.Wake.VK.cauchySeq_approx
#print axioms Karman.Wake.VK.jetV_testJet
#print axioms Karman.Wake.VK.jetV_curlField
