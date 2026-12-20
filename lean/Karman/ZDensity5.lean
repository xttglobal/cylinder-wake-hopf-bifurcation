import Karman.ZDensity3
import Karman.ZDensity4
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Z-density, step 4b: the solenoidal cutoff

χ₁(x) = smoothTransition((4 − |x|²)/3) is smooth, equal to 1 on r ≤ 1 and to 0 on r ≥ 2; χ_R(x) = χ₁(x/R) has
|∂χ_R| ≤ K₁/R, |∂∂χ_R| ≤ K₂/R², and its derivatives vanish off R ≤ r ≤ 2R. For a test field φ with stream s and a
constant c, `cutField φ R c = χ_R φ + (s − c)∇^⊥χ_R` (= ∇^⊥(χ_R(s − c))) is a test field for R > 1
(`test_cutField`), with the derivative formula `partialD_cutField`.
-/

noncomputable section
namespace Karman.Wake.ZDens
open MeasureTheory Set Filter
open scoped Topology ContDiff

/-! ## The fixed cutoff -/

/-- χ₁(x) = smoothTransition((4 − |x|²)/3). -/
def chi1 (x : Point) : ℝ := Real.smoothTransition ((4 - (x.1 ^ 2 + x.2 ^ 2)) / 3)

lemma contDiff_chi1 : ContDiff ℝ ∞ chi1 := by
  have h : ContDiff ℝ ∞ fun x : Point => (4 - (x.1 ^ 2 + x.2 ^ 2)) / 3 := by fun_prop
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp h

lemma radius_sq (x : Point) : radius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma radius_nonneg (x : Point) : 0 ≤ radius x := Real.sqrt_nonneg _

lemma chi1_eq_one {x : Point} (h : radius x ≤ 1) : chi1 x = 1 := by
  have h2 : radius x ^ 2 ≤ 1 := by nlinarith [radius_nonneg x]
  rw [radius_sq] at h2
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma chi1_eq_zero {x : Point} (h : 2 ≤ radius x) : chi1 x = 0 := by
  have h2 : 4 ≤ radius x ^ 2 := by nlinarith
  rw [radius_sq] at h2
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma chi1_nonneg (x : Point) : 0 ≤ chi1 x := Real.smoothTransition.nonneg _
lemma chi1_le_one (x : Point) : chi1 x ≤ 1 := Real.smoothTransition.le_one _

/-- The open set where χ₁ is locally constant. -/
def Ofl : Set Point := {x | radius x < 1} ∪ {x | 2 < radius x}

lemma isOpen_Ofl : IsOpen Ofl :=
  (isOpen_lt Annulus.continuous_radius continuous_const).union
    (isOpen_lt continuous_const Annulus.continuous_radius)

lemma partialD_eq_zero_of_eventuallyConst {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Point → F} {x : Point} {a : F} (h : g =ᶠ[𝓝 x] fun _ => a) (i : Idx) : partialD i g x = 0 := by
  simp [partialD, h.fderiv_eq]

lemma chi1_eventually {x : Point} (hx : x ∈ Ofl) : ∃ a : ℝ, chi1 =ᶠ[𝓝 x] fun _ => a := by
  rcases hx with hx | hx
  · refine ⟨1, ?_⟩
    filter_upwards [(isOpen_lt Annulus.continuous_radius continuous_const).mem_nhds hx] with y hy
    exact chi1_eq_one (le_of_lt hy)
  · refine ⟨0, ?_⟩
    filter_upwards [(isOpen_lt continuous_const Annulus.continuous_radius).mem_nhds hx] with y hy
    exact chi1_eq_zero (le_of_lt hy)

lemma pd1_chi1_zero {x : Point} (hx : x ∈ Ofl) (i : Idx) : partialD i chi1 x = 0 := by
  obtain ⟨a, ha⟩ := chi1_eventually hx
  exact partialD_eq_zero_of_eventuallyConst ha i

lemma pd2_chi1_zero {x : Point} (hx : x ∈ Ofl) (i j : Idx) : partialD j (partialD i chi1) x = 0 := by
  have h : partialD i chi1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ofl.mem_nhds hx] with y hy
    exact pd1_chi1_zero hy i
  exact partialD_eq_zero_of_eventuallyConst h j

lemma contDiff_partialD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Point → F}
    (hg : ContDiff ℝ ∞ g) (i : Idx) : ContDiff ℝ ∞ (partialD i g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hasCompactSupport_chi1 : HasCompactSupport chi1 := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Point) 2) fun x hx => ?_
  refine chi1_eq_zero ?_
  by_contra h
  push Not at h
  exact hx (by rw [mem_closedBall_zero_iff]; exact (norm_le_radius x).trans h.le)

lemma hasCompactSupport_partialD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Point → F}
    (hg : HasCompactSupport g) (i : Idx) : HasCompactSupport (partialD i g) :=
  hg.fderiv_apply (𝕜 := ℝ) (axis i)

lemma exists_bound_of_cs {g : Point → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |g x| ≤ K := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

lemma exists_K1 : ∃ K : ℝ, 0 ≤ K ∧ ∀ i x, |partialD i chi1 x| ≤ K := by
  have h := fun i : Idx => exists_bound_of_cs (contDiff_partialD contDiff_chi1 i).continuous
    (hasCompactSupport_partialD hasCompactSupport_chi1 i)
  obtain ⟨K0, h0, hK0⟩ := h 0
  obtain ⟨K1, h1, hK1⟩ := h 1
  refine ⟨max K0 K1, le_max_of_le_left h0, fun i x => ?_⟩
  fin_cases i
  · exact (hK0 x).trans (le_max_left _ _)
  · exact (hK1 x).trans (le_max_right _ _)

lemma exists_K2 : ∃ K : ℝ, 0 ≤ K ∧ ∀ i j x, |partialD j (partialD i chi1) x| ≤ K := by
  have h := fun i j : Idx => exists_bound_of_cs
    (contDiff_partialD (contDiff_partialD contDiff_chi1 i) j).continuous
    (hasCompactSupport_partialD (hasCompactSupport_partialD hasCompactSupport_chi1 i) j)
  obtain ⟨a, ha, hA⟩ := h 0 0
  obtain ⟨b, hb, hB⟩ := h 0 1
  obtain ⟨c, hc, hC⟩ := h 1 0
  obtain ⟨d, hd, hD⟩ := h 1 1
  refine ⟨max (max a b) (max c d), le_max_of_le_left (le_max_of_le_left ha), fun i j x => ?_⟩
  fin_cases i <;> fin_cases j
  · exact (hA x).trans (le_max_of_le_left (le_max_left _ _))
  · exact (hB x).trans (le_max_of_le_left (le_max_right _ _))
  · exact (hC x).trans (le_max_of_le_right (le_max_left _ _))
  · exact (hD x).trans (le_max_of_le_right (le_max_right _ _))

/-! ## Scaling -/

lemma partialD_comp_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Point → F}
    (hg : Differentiable ℝ g) (a : ℝ) (i : Idx) (x : Point) :
    partialD i (fun y => g (a • y)) x = a • partialD i g (a • x) := by
  have hs : HasFDerivAt (fun y : Point => a • y) (a • ContinuousLinearMap.id ℝ Point) x :=
    (hasFDerivAt_id x).const_smul a
  have h : HasFDerivAt (fun y => g (a • y)) ((fderiv ℝ g (a • x)).comp
      (a • ContinuousLinearMap.id ℝ Point)) x := (hg (a • x)).hasFDerivAt.comp x hs
  rw [partialD, h.fderiv]
  simp
  rfl

lemma partialD_const_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Point → F}
    (hg : Differentiable ℝ g) (a : ℝ) (i : Idx) (x : Point) :
    partialD i (fun y => a • g y) x = a • partialD i g x := by
  have h : HasFDerivAt (fun y => a • g y) (a • fderiv ℝ g x) x := ((hg x).hasFDerivAt).const_smul a
  rw [partialD, h.fderiv]
  simp
  rfl

/-- χ_R(x) = χ₁(x/R). -/
def chiR (R : ℝ) (x : Point) : ℝ := chi1 (R⁻¹ • x)

lemma radius_smul {a : ℝ} (ha : 0 ≤ a) (x : Point) : radius (a • x) = a * radius x := by
  unfold radius
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (a * x.1) ^ 2 + (a * x.2) ^ 2 = a ^ 2 * (x.1 ^ 2 + x.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

lemma contDiff_chiR (R : ℝ) : ContDiff ℝ ∞ (chiR R) :=
  contDiff_chi1.comp (contDiff_id.const_smul R⁻¹)

lemma partialD_chiR (R : ℝ) (i : Idx) :
    partialD i (chiR R) = fun x => R⁻¹ * partialD i chi1 (R⁻¹ • x) := by
  funext x
  exact partialD_comp_smul (contDiff_chi1.differentiable (by simp)) R⁻¹ i x

lemma partialD2_chiR (R : ℝ) (i j : Idx) (x : Point) :
    partialD j (partialD i (chiR R)) x = R⁻¹ * (R⁻¹ * partialD j (partialD i chi1) (R⁻¹ • x)) := by
  rw [partialD_chiR]
  have hd : Differentiable ℝ (partialD i chi1) :=
    (contDiff_partialD contDiff_chi1 i).differentiable (by simp)
  have := partialD_const_smul (g := fun y => partialD i chi1 (R⁻¹ • y))
    (fun y => (hd (R⁻¹ • y)).comp y ((differentiableAt_id).const_smul R⁻¹)) R⁻¹ j x
  simp only [smul_eq_mul] at this
  rw [this, partialD_comp_smul hd R⁻¹ j x, smul_eq_mul]

variable {R : ℝ}

lemma chiR_mem (x : Point) : 0 ≤ chiR R x ∧ chiR R x ≤ 1 := ⟨chi1_nonneg _, chi1_le_one _⟩

lemma radius_inv_smul (hR : 0 < R) (x : Point) : radius (R⁻¹ • x) = radius x / R := by
  rw [radius_smul (inv_nonneg.2 hR.le), inv_mul_eq_div]

lemma chiR_eq_one (hR : 0 < R) {x : Point} (h : radius x ≤ R) : chiR R x = 1 :=
  chi1_eq_one (by rw [radius_inv_smul hR, div_le_one hR]; exact h)

lemma chiR_eq_zero (hR : 0 < R) {x : Point} (h : 2 * R ≤ radius x) : chiR R x = 0 :=
  chi1_eq_zero (by rw [radius_inv_smul hR, le_div_iff₀ hR]; exact h)

lemma mem_Ofl_of (hR : 0 < R) {x : Point} (h : radius x < R ∨ 2 * R < radius x) : R⁻¹ • x ∈ Ofl := by
  rcases h with h | h
  · left; show radius (R⁻¹ • x) < 1; rw [radius_inv_smul hR, div_lt_one hR]; exact h
  · right; show 2 < radius (R⁻¹ • x); rw [radius_inv_smul hR, lt_div_iff₀ hR]; exact h

lemma pd1_chiR_zero (hR : 0 < R) {x : Point} (h : radius x < R ∨ 2 * R < radius x) (i : Idx) :
    partialD i (chiR R) x = 0 := by
  rw [partialD_chiR]
  show R⁻¹ * partialD i chi1 (R⁻¹ • x) = 0
  rw [pd1_chi1_zero (mem_Ofl_of hR h), mul_zero]

lemma pd2_chiR_zero (hR : 0 < R) {x : Point} (h : radius x < R ∨ 2 * R < radius x) (i j : Idx) :
    partialD j (partialD i (chiR R)) x = 0 := by
  rw [partialD2_chiR, pd2_chi1_zero (mem_Ofl_of hR h), mul_zero, mul_zero]

lemma pd1_chiR_bound (hR : 0 < R) {K : ℝ} (hK : ∀ i x, |partialD i chi1 x| ≤ K) (i : Idx) (x : Point) :
    |partialD i (chiR R) x| ≤ K / R := by
  rw [partialD_chiR]
  show |R⁻¹ * partialD i chi1 (R⁻¹ • x)| ≤ K / R
  rw [abs_mul, abs_inv, abs_of_pos hR, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hK i _) hR.le

lemma pd2_chiR_bound (hR : 0 < R) {K : ℝ} (hK : ∀ i j x, |partialD j (partialD i chi1) x| ≤ K)
    (i j : Idx) (x : Point) : |partialD j (partialD i (chiR R)) x| ≤ K / R ^ 2 := by
  rw [partialD2_chiR, abs_mul, abs_mul, abs_inv, abs_of_pos hR, ← mul_assoc, ← mul_inv,
    inv_mul_eq_div, pow_two]
  exact div_le_div_of_nonneg_right (hK i j _) (by positivity)

/-! ## The cutoff field -/

/-- The sign and index of ∇^⊥ = (∂₁, −∂₀). -/
def sgn (k : Idx) : ℝ := if k = 0 then 1 else -1
def swp (k : Idx) : Idx := if k = 0 then 1 else 0

lemma abs_sgn (k : Idx) : |sgn k| = 1 := by
  unfold sgn; split_ifs <;> simp

/-- (∇^⊥χ_R)_k. -/
def perp (R : ℝ) (k : Idx) (x : Point) : ℝ := sgn k * partialD (swp k) (chiR R) x

/-- χ_R φ + (s − c)∇^⊥χ_R. -/
def cutField (φ : Field ℂ) (R : ℝ) (c : ℂ) : Field ℂ :=
  fun x k => chiR R x • φ x k + perp R k x • (stream φ x - c)

lemma contDiff_perp (R : ℝ) (k : Idx) : ContDiff ℝ ∞ (perp R k) :=
  contDiff_const.mul (contDiff_partialD (contDiff_chiR R) (swp k))

lemma partialD_perp (R : ℝ) (k j : Idx) (x : Point) :
    partialD j (perp R k) x = sgn k * partialD j (partialD (swp k) (chiR R)) x := by
  have hd : Differentiable ℝ (partialD (swp k) (chiR R)) :=
    (contDiff_partialD (contDiff_chiR R) (swp k)).differentiable (by simp)
  have := partialD_const_smul hd (sgn k) j x
  simp only [smul_eq_mul] at this
  exact this

lemma perp_zero (hR : 0 < R) {x : Point} (h : radius x < R ∨ 2 * R < radius x) (k : Idx) :
    perp R k x = 0 := by
  rw [perp, pd1_chiR_zero hR h, mul_zero]

lemma sol_of_test {φ : Field ℂ} (hφ : Test φ) : Sol φ := fun z => by
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have h0 := partialD_apply_comp hd 0 0 z
  have h1 := partialD_apply_comp hd 1 1 z
  unfold partialD at h0 h1 ⊢
  rw [h0, h1]
  exact hφ.2.2.2 z

lemma contDiff_cutField {φ : Field ℂ} (hφ : Test φ) (R : ℝ) (c : ℂ) :
    ContDiff ℝ ∞ (cutField φ R c) := by
  have hs := contDiff_stream hφ.1 (sol_of_test hφ)
  refine contDiff_pi.2 fun k => ?_
  exact ((contDiff_chiR R).smul (contDiff_pi.1 hφ.1 k)).add
    ((contDiff_perp R k).smul (hs.sub contDiff_const))

lemma cutField_eq_zero (hR : 0 < R) {φ : Field ℂ} {c : ℂ} {x : Point} (h : 2 * R < radius x) :
    cutField φ R c x = 0 := by
  funext k
  simp [cutField, chiR_eq_zero hR h.le, perp_zero hR (Or.inr h)]

lemma pd_comm {g : Point → ℝ} (hg : ContDiff ℝ ∞ g) (x : Point) :
    partialD 0 (partialD 1 g) x = partialD 1 (partialD 0 g) x := by
  have hg2 : ContDiff ℝ 2 g := by exact_mod_cast contDiff_infty.mp hg 2
  have hdf : Differentiable ℝ (fderiv ℝ g) :=
    (hg2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsym := (hg2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have d : ∀ v w : Point, fderiv ℝ (fun z => fderiv ℝ g z w) x v
      = fderiv ℝ (fderiv ℝ g) x v w := fun v w => by
    rw [fderiv_clm_apply (hdf x) (differentiableAt_const w)]
    simp
  unfold partialD
  rw [d, d, hsym (axis 0) (axis 1)]

/-- The derivative of the cutoff field. -/
theorem partialD_cutField {φ : Field ℂ} (hφ : Test φ) (R : ℝ) (c : ℂ) (j k : Idx) (x : Point) :
    partialD j (cutField φ R c) x k = partialD j (chiR R) x • φ x k + chiR R x • partialD j φ x k +
      partialD j (perp R k) x • (stream φ x - c) + perp R k x • partialD j (stream φ) x := by
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hsd : Differentiable ℝ (stream φ) :=
    (contDiff_stream hφ.1 (sol_of_test hφ)).differentiable (by simp)
  have hχd : Differentiable ℝ (chiR R) := (contDiff_chiR R).differentiable (by simp)
  have hpd : Differentiable ℝ (perp R k) := (contDiff_perp R k).differentiable (by simp)
  rw [← partialD_apply_comp ((contDiff_cutField hφ R c).differentiable (by simp)) j k x]
  have hφk : HasFDerivAt (fun y => φ y k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℂ) k).comp (fderiv ℝ φ x)) x := by
    have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Idx => ℂ) k (φ x)
    exact h1.comp x (hd x).hasFDerivAt
  have h1 := (hχd x).hasFDerivAt.smul hφk
  have h2 := (hpd x).hasFDerivAt.smul ((hsd x).hasFDerivAt.sub_const c)
  have h3 : HasFDerivAt (fun y => chiR R y • φ y k + perp R k y • (stream φ y - c)) _ x := h1.add h2
  have e : (fun y => cutField φ R c y k) = fun y => chiR R y • φ y k + perp R k y • (stream φ y - c) := rfl
  rw [e, h3.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  unfold partialD
  abel

/-- **The cutoff field is a test field.** -/
theorem test_cutField {φ : Field ℂ} (hφ : Test φ) (hR : 1 < R) (c : ℂ) : Test (cutField φ R c) := by
  have hR0 : 0 < R := by linarith
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hs1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hsd : Differentiable ℝ (stream φ) :=
    (contDiff_stream hφ.1 (sol_of_test hφ)).differentiable (by simp)
  have hχd : Differentiable ℝ (chiR R) := (contDiff_chiR R).differentiable (by simp)
  have hpd : ∀ k, Differentiable ℝ (perp R k) := fun k =>
    (contDiff_perp R k).differentiable (by simp)
  refine ⟨contDiff_cutField hφ R c, ?_, ?_, ?_⟩
  · -- compact support: inside the closed ball of radius 2R + 1
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Point) (2 * R + 1)) fun x hx => ?_
    refine cutField_eq_zero hR0 ?_
    by_contra h
    push Not at h
    exact hx (by rw [mem_closedBall_zero_iff]; linarith [norm_le_radius x])
  · -- support in Ω
    have hsub : Function.support (cutField φ R c) ⊆ Function.support φ ∪ {x | R ≤ radius x} := by
      intro x hx
      by_contra h
      simp only [mem_union, Function.mem_support, not_or, not_not, mem_setOf_eq, not_le] at h
      apply hx
      funext k
      simp [cutField, h.1, perp_zero hR0 (Or.inl h.2)]
    have hcl : IsClosed {x : Point | R ≤ radius x} := isClosed_le continuous_const Annulus.continuous_radius
    refine (closure_mono hsub).trans ?_
    rw [closure_union, hcl.closure_eq]
    refine union_subset hφ.2.2.1 fun x hx => ?_
    show 1 < radius x
    exact lt_of_lt_of_le hR hx
  · -- divergence
    intro x
    have hs1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
    rw [partialD_cutField hφ R c 0 0 x, partialD_cutField hφ R c 1 1 x,
      partialD_perp, partialD_perp, stream_partial0 hs1 (sol_of_test hφ) x,
      stream_partial1 hs1 (sol_of_test hφ) x]
    have hsym := congrArg (fun t : ℝ => (t : ℂ)) (pd_comm (contDiff_chiR R) x)
    have hdiv := hφ.2.2.2 x
    simp only [perp, sgn, swp, if_true, one_ne_zero, if_false,
      Complex.real_smul] at hsym ⊢
    push_cast at hsym ⊢
    linear_combination ((chiR R x : ℝ) : ℂ) * hdiv + (stream φ x - c) * hsym

end Karman.Wake.ZDens
