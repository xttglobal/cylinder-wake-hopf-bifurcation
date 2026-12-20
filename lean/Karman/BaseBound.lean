import Karman.BaseBoundStrip
import Karman.BaseSymmetry
import Karman.TransportMap
import Karman.ConcretePencil

/-! # The base field as a bounded measurable transport field

`notes/lean/base-bound-spec.md`. For every real l (no range restriction is needed):

* `measurable_baseFlow`: x ↦ C_l(x) = `baseFlow l x` is measurable.
* `baseOpen l`: an open set of full measure (`isOpen_baseOpen`, `volume_baseSeam`). It is the open disc r < 1
  together with the points r > 1, y ≠ 0 whose log radius and angle arccos(x₁/r) avoid the two finite seam
  sets `seamXi l`, `seamTheta l` (spline knots and cutoff break points, chosen by `matched_tame`).
  `baseSeam l` is its complement, a closed null set.
* `baseField l := (baseOpen l).indicator (baseFlow l)`, equal to `baseFlow l` a.e. (`baseField_ae_eq`), and
  bounded: `baseField_bounded : ∃ B, 0 ≤ B ∧ ∀ x k, |baseField l x k| ≤ B`.
* `VK.transOp_congr_ae`: transport fields equal dx-a.e. give the same `transOp`.
* `baseTransport l = transOp (rotKappa 1) (e₁ + baseField l)` (the block W of the pencil, which itself carries the
  factor λ_c: L = (λ_c/λ)𝒦 + μ̂𝓜 + λ_c W), and any bounded measurable representative
  of e₁ + C_l gives the same operator (`baseTransport_eq_of_ae`).

The bound: on r > 1, y > 0, Ψ(x) = y + p(Φ(x)) with Φ = (log r, θ) = (Re log z, Im log z), z = x₁ + i x₂, so
D(p ∘ Φ) = Dp ∘ (w ↦ w/z) and |C_l(x)_k| ≤ ‖Dp(Φ x)‖/r ≤ C e^{log r}/r = C (`matched_tame`). On y < 0 the
reflection `base_symmetry` reduces to y > 0; inside the disc C_l = −e₁.

Controls: `baseField_origin` (C_l = −e₁ at the origin, so `baseField` is not zero) and
`control_unbounded` (for the stream x₂² the analogous a.e. bound is false).
-/

noncomputable section
namespace Karman.Wake
open Real Filter Set MeasureTheory Karman.Wake.BaseBound
open scoped Topology

/-! ## Seams and the open set -/

/-- Finite seam sets and constant for `matched_tame l`. -/
def seamXi (l : ℝ) : Finset ℝ := (Base.matched_tame l).choose
def seamTheta (l : ℝ) : Finset ℝ := (Base.matched_tame l).choose_spec.choose
def matchedConst (l : ℝ) : ℝ := (Base.matched_tame l).choose_spec.choose_spec.choose

lemma matchedConst_spec (l : ℝ) : 0 ≤ matchedConst l ∧ ∀ q ∈ strip, q.1 ∉ seamXi l →
    q.2 ∉ seamTheta l → DifferentiableAt ℝ (fun q : ℝ × ℝ => Base.matched l q.1 q.2) q ∧
      ‖Base.matched l q.1 q.2‖ ≤ matchedConst l * exp (1 * q.1) ∧
      ‖fderiv ℝ (fun q : ℝ × ℝ => Base.matched l q.1 q.2) q‖ ≤ matchedConst l * exp (1 * q.1) :=
  (Base.matched_tame l).choose_spec.choose_spec.choose_spec

/-- The polar angle in [0, π] used by `baseStream`. -/
def polarAngle (x : Point) : ℝ := Real.arccos (x.1 / radius x)

/-- Open disc, together with r > 1, y ≠ 0, log r ∉ seamXi, angle ∉ seamTheta. -/
def baseOpen (l : ℝ) : Set Point :=
  {x | radius x < 1} ∪ ({x | 1 < radius x ∧ x.2 ≠ 0} ∩
    ((fun x => Real.log (radius x)) ⁻¹' (↑(seamXi l) : Set ℝ)ᶜ ∩ polarAngle ⁻¹' (↑(seamTheta l) : Set ℝ)ᶜ))

/-- The seams: the closed complement of `baseOpen l`. -/
def baseSeam (l : ℝ) : Set Point := (baseOpen l)ᶜ

lemma continuous_radius : Continuous radius := by
  unfold radius; fun_prop

lemma radius_pos_of_ne {x : Point} (h : x.2 ≠ 0) : 0 < radius x := by
  unfold radius
  exact sqrt_pos.2 (by have := sq_pos_of_ne_zero h; positivity)

lemma isOpen_baseOpen (l : ℝ) : IsOpen (baseOpen l) := by
  have hS : IsOpen {x : Point | 1 < radius x ∧ x.2 ≠ 0} :=
    (isOpen_lt continuous_const continuous_radius).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hr : ∀ x ∈ {x : Point | 1 < radius x ∧ x.2 ≠ 0}, radius x ≠ 0 := fun x hx =>
    (lt_trans one_pos hx.1).ne'
  have c1 : ContinuousOn (fun x : Point => Real.log (radius x)) {x | 1 < radius x ∧ x.2 ≠ 0} :=
    continuous_radius.continuousOn.log hr
  have c2 : ContinuousOn polarAngle {x : Point | 1 < radius x ∧ x.2 ≠ 0} := by
    unfold polarAngle
    exact continuous_arccos.comp_continuousOn
      (continuous_fst.continuousOn.div continuous_radius.continuousOn hr)
  have hK1 : IsOpen ((↑(seamXi l) : Set ℝ)ᶜ) := (seamXi l).finite_toSet.isClosed.isOpen_compl
  have hK2 : IsOpen ((↑(seamTheta l) : Set ℝ)ᶜ) := (seamTheta l).finite_toSet.isClosed.isOpen_compl
  have h1 := c1.isOpen_inter_preimage hS hK1
  have h2 := (c2.mono inter_subset_left).isOpen_inter_preimage h1 hK2
  refine (isOpen_lt continuous_radius continuous_const).union ?_
  rw [← inter_assoc]
  exact h2

lemma isClosed_baseSeam (l : ℝ) : IsClosed (baseSeam l) := (isOpen_baseOpen l).isClosed_compl

/-! ## Null sets -/

lemma finite_sq_eq (s : ℝ) : {b : ℝ | b ^ 2 = s}.Finite := by
  refine (Set.toFinite ({√s, -√s} : Set ℝ)).subset fun b hb => ?_
  have hb : b ^ 2 = s := hb
  have : |b| = √s := by rw [← hb, sqrt_sq_eq_abs]
  rcases (abs_eq (sqrt_nonneg s)).1 this with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma volume_null_of_slices {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (h : ∀ a : ℝ, (Prod.mk a ⁻¹' S).Finite) : volume S = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  have : ∀ a : ℝ, volume (Prod.mk a ⁻¹' S) = 0 := fun a => (h a).measure_zero _
  simp [this]

lemma volume_radius_eq (c : ℝ) : volume {x : Point | radius x = c} = 0 := by
  refine volume_null_of_slices (continuous_radius.measurable (measurableSet_singleton c)) fun a => ?_
  refine (finite_sq_eq (c ^ 2 - a ^ 2)).subset fun b hb => ?_
  have hb : √(a ^ 2 + b ^ 2) = c := hb
  have h0 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  show b ^ 2 = c ^ 2 - a ^ 2
  rw [← hb, sq_sqrt h0]; ring

lemma volume_snd_eq_zero : volume {x : Point | x.2 = 0} = 0 := by
  refine volume_null_of_slices (measurableSet_eq_fun measurable_snd measurable_const) fun a => ?_
  refine (Set.finite_singleton (0 : ℝ)).subset fun b hb => ?_
  exact hb

lemma volume_fst_eq_zero : volume {x : Point | x.1 = 0} = 0 := by
  have : {x : Point | x.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    ext x; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma volume_polarAngle_eq (c : ℝ) : volume {x : Point | polarAngle x = c} = 0 := by
  have hu : ∀ x : Point, -1 ≤ x.1 / radius x ∧ x.1 / radius x ≤ 1 := fun x => by
    by_cases h : radius x = 0
    · simp [h]
    have hr : 0 < radius x := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm h)
    have : |x.1| ≤ radius x := by
      unfold radius
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by nlinarith [sq_nonneg x.2])
    rw [← abs_le, abs_div, abs_of_pos hr, div_le_one hr]
    exact this
  have hcos : ∀ x : Point, polarAngle x = c → x.1 / radius x = cos c := fun x hx => by
    rw [← hx, polarAngle, cos_arccos (hu x).1 (hu x).2]
  by_cases hc : cos c = 0
  · refine measure_mono_null (fun x hx => ?_) volume_fst_eq_zero
    have := hcos x hx
    rw [hc, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · show x.1 = 0
      have h3 : x.1 ^ 2 + x.2 ^ 2 = 0 := by
        have h' : √(x.1 ^ 2 + x.2 ^ 2) = 0 := h
        rwa [sqrt_eq_zero (by positivity)] at h'
      have h4 := sq_nonneg x.1
      have h5 := sq_nonneg x.2
      have h6 : x.1 ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 h6
  · refine measure_mono_null (t := {x : Point | x.2 ^ 2 * cos c ^ 2 = x.1 ^ 2 * sin c ^ 2})
      (fun x hx => ?_) ?_
    · have h := hcos x hx
      have hr : radius x ≠ 0 := by
        intro h0; rw [h0, div_zero] at h; exact hc h.symm
      have hr' : 0 < radius x := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hr)
      have h1 : x.1 = cos c * radius x := by rw [div_eq_iff hr] at h; exact h
      have h2 : radius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
        unfold radius; rw [sq_sqrt (by positivity)]
      show x.2 ^ 2 * cos c ^ 2 = x.1 ^ 2 * sin c ^ 2
      have hs : sin c ^ 2 = 1 - cos c ^ 2 := by rw [← sin_sq_add_cos_sq c]; ring
      rw [hs]
      have h3 : x.1 ^ 2 = cos c ^ 2 * radius x ^ 2 := by rw [h1]; ring
      linear_combination (-(cos c ^ 2)) * h2 - h3
    · refine volume_null_of_slices (measurableSet_eq_fun (by fun_prop) (by fun_prop)) fun a => ?_
      refine (finite_sq_eq (a ^ 2 * sin c ^ 2 / cos c ^ 2)).subset fun b hb => ?_
      have hb : b ^ 2 * cos c ^ 2 = a ^ 2 * sin c ^ 2 := hb
      show b ^ 2 = a ^ 2 * sin c ^ 2 / cos c ^ 2
      have : cos c ^ 2 ≠ 0 := pow_ne_zero 2 hc
      rw [eq_div_iff this]
      exact hb

theorem volume_baseSeam (l : ℝ) : volume (baseSeam l) = 0 := by
  refine measure_mono_null (t := {x : Point | radius x = 1} ∪ {x : Point | x.2 = 0} ∪
      (⋃ c ∈ (↑(seamXi l) : Set ℝ), {x : Point | radius x = exp c}) ∪
      ⋃ c ∈ (↑(seamTheta l) : Set ℝ), {x : Point | polarAngle x = c}) ?_ ?_
  · intro x hx
    have hx' : x ∉ baseOpen l := hx
    have h1 : ¬ radius x < 1 := fun h => hx' (Or.inl h)
    rcases lt_or_eq_of_le (not_lt.1 h1) with hr | hr
    · by_cases hy : x.2 = 0
      · exact Or.inl (Or.inl (Or.inr hy))
      by_cases hl : Real.log (radius x) ∈ seamXi l
      · refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, hl, ?_⟩))
        show radius x = exp (Real.log (radius x))
        rw [exp_log (lt_trans one_pos hr)]
      · by_cases hθ : polarAngle x ∈ seamTheta l
        · exact Or.inr (mem_iUnion₂.2 ⟨_, hθ, rfl⟩)
        · exact absurd (Or.inr ⟨⟨hr, hy⟩, hl, hθ⟩) hx'
    · exact Or.inl (Or.inl (Or.inl hr.symm))
  · refine measure_union_null (measure_union_null (measure_union_null (volume_radius_eq 1)
      volume_snd_eq_zero) ?_) ?_
    · exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun c _ => volume_radius_eq _
    · exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun c _ =>
        volume_polarAngle_eq _

/-! ## The field -/

theorem measurable_baseFlow (l : ℝ) : Measurable (baseFlow l) := by
  refine measurable_pi_lambda _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · have : (fun x => baseFlow l x 0) = fun x => fderiv ℝ (baseStream l) x (0, 1) - 1 :=
      funext fun x => (baseFlow_stream l x).1
    rw [this]
    exact (measurable_fderiv_apply_const ℝ (baseStream l) ((0 : ℝ), (1 : ℝ))).sub_const 1
  · have : (fun x => baseFlow l x 1) = fun x => -fderiv ℝ (baseStream l) x (1, 0) :=
      funext fun x => (baseFlow_stream l x).2
    rw [this]
    exact (measurable_fderiv_apply_const ℝ (baseStream l) ((1 : ℝ), (0 : ℝ))).neg

/-- C_l off the seams, 0 on them. -/
def baseField (l : ℝ) : Point → Idx → ℝ := (baseOpen l).indicator (baseFlow l)

open Classical in
lemma baseField_apply (l : ℝ) (x : Point) (k : Idx) :
    baseField l x k = if x ∈ baseOpen l then baseFlow l x k else 0 := by
  unfold baseField
  rw [Set.indicator_apply]
  split_ifs <;> rfl

theorem measurable_baseField (l : ℝ) : Measurable (baseField l) :=
  (measurable_baseFlow l).indicator (isOpen_baseOpen l).measurableSet

theorem baseField_ae_eq (l : ℝ) : baseField l =ᵐ[volume] baseFlow l := by
  have h : ∀ᵐ x ∂(volume : Measure Point), x ∈ baseOpen l := ae_iff.2 (volume_baseSeam l)
  filter_upwards [h] with x hx
  funext k
  rw [baseField_apply, if_pos hx]

/-! ## The bound -/

lemma baseFlow_disc (l : ℝ) {x : Point} (hx : radius x < 1) :
    baseFlow l x 0 = -1 ∧ baseFlow l x 1 = 0 := by
  have e : baseStream l =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    unfold baseStream
    dsimp only
    exact if_pos (show √(y.1 ^ 2 + y.2 ^ 2) ≤ 1 from hy.le)
  have hf : fderiv ℝ (baseStream l) x = 0 := by rw [e.fderiv_eq]; simp
  rw [(baseFlow_stream l x).1, (baseFlow_stream l x).2, hf]
  simp

lemma abs_x1_lt_radius {x : Point} (hy : x.2 ≠ 0) : -radius x < x.1 ∧ x.1 < radius x := by
  have h : x.1 ^ 2 < radius x ^ 2 := by
    unfold radius
    rw [sq_sqrt (by positivity)]
    have := sq_pos_of_ne_zero hy
    linarith
  exact abs_lt_of_sq_lt_sq' h (sqrt_nonneg _)

/-- Upper half plane: |C_l(x)_k| ≤ ‖Dp(Φ x)‖/r. -/
lemma baseFlow_upper (l : ℝ) {x : Point} (hr : 1 < radius x) (hy : 0 < x.2) {C : ℝ}
    (hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => Base.matched l q.1 q.2)
      (Real.log (radius x), polarAngle x))
    (hC : ‖fderiv ℝ (fun q : ℝ × ℝ => Base.matched l q.1 q.2) (Real.log (radius x), polarAngle x)‖ ≤
      C * exp (1 * Real.log (radius x))) (k : Idx) :
    |baseFlow l x k| ≤ C := by
  set P := fun q : ℝ × ℝ => Base.matched l q.1 q.2 with hP
  set z : ℂ := Complex.equivRealProdCLM.symm x with hz
  have hzim : z.im = x.2 := by simp [hz]
  have hzn : ‖z‖ = radius x := by
    rw [hz, Complex.equivRealProdCLM_symm_apply, Complex.norm_add_mul_I]; rfl
  have hr0 : 0 < radius x := lt_trans one_pos hr
  have hslit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inr (by rw [hzim]; exact hy.ne'))
  set Φ : Point → ℝ × ℝ := fun y =>
    Complex.equivRealProdCLM (Complex.log (Complex.equivRealProdCLM.symm y)) with hΦdef
  have hΦ : ∀ y : Point, 0 < y.2 → Φ y = (Real.log (radius y), polarAngle y) := fun y hy' => by
    have hw : ‖Complex.equivRealProdCLM.symm y‖ = radius y := by
      rw [Complex.equivRealProdCLM_symm_apply, Complex.norm_add_mul_I]; rfl
    have hwim : (Complex.equivRealProdCLM.symm y).im = y.2 := by simp
    have hwre : (Complex.equivRealProdCLM.symm y).re = y.1 := by simp
    rw [hΦdef]
    dsimp only
    rw [Complex.equivRealProdCLM_apply, Complex.log_re, Complex.log_im, hw,
      Complex.arg_of_im_pos (by rw [hwim]; exact hy'), hwre, hw]
    try rfl
  have hlog : HasFDerivAt Complex.log
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ) z :=
    (Complex.hasStrictDerivAt_log hslit).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  set Φ' : Point →L[ℝ] ℝ × ℝ := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
    (((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ).comp
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) with hΦ'def
  have hin := HasFDerivAt.comp (g := Complex.log) x hlog
    (Complex.equivRealProdCLM.symm.hasFDerivAt (x := x))
  have hout := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp x hin
  have hΦd : HasFDerivAt Φ Φ' x := by rw [hΦdef]; exact hout
  have hx' : Φ x = (Real.log (radius x), polarAngle x) := hΦ x hy
  have hd' : DifferentiableAt ℝ P (Φ x) := by rw [hx']; exact hd
  have hloc : baseStream l =ᶠ[𝓝 x] fun y => y.2 + P (Φ y) := by
    filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds hr),
      continuous_snd.continuousAt.eventually (lt_mem_nhds hy)] with y h1 h2
    rw [hΦ y h2]
    have h1' : ¬ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ≤ 1 := not_le.2 h1
    unfold baseStream
    simp only [h1', if_false, not_lt.2 h2.le]
    rfl
  have hfd : HasFDerivAt (baseStream l)
      (ContinuousLinearMap.snd ℝ ℝ ℝ + (fderiv ℝ P (Real.log (radius x), polarAngle x)).comp Φ') x := by
    have := (hasFDerivAt_snd.add (hd'.hasFDerivAt.comp x hΦd)).congr_of_eventuallyEq hloc
    rwa [hx'] at this
  set A := fderiv ℝ P (Real.log (radius x), polarAngle x) with hAdef
  have hA : ‖A‖ ≤ C * radius x := by
    rw [one_mul, exp_log hr0] at hC; exact hC
  have hL : ∀ w : ℂ, ‖Complex.equivRealProdCLM w‖ ≤ ‖w‖ := fun w => by
    rw [Complex.equivRealProdCLM_apply]
    exact norm_prod_le_iff.2 ⟨by simpa using Complex.abs_re_le_norm w,
      by simpa using Complex.abs_im_le_norm w⟩
  have hΦv : ∀ v : Point, ‖Complex.equivRealProdCLM.symm v‖ = 1 → ‖Φ' v‖ ≤ (radius x)⁻¹ :=
    fun v hv => by
      change ‖Complex.equivRealProdCLM ((Complex.equivRealProdCLM.symm v) • z⁻¹)‖ ≤ _
      refine (hL _).trans ?_
      rw [norm_smul, hv, one_mul, norm_inv, hzn]
  have key : ∀ v : Point, ‖Complex.equivRealProdCLM.symm v‖ = 1 → |A (Φ' v)| ≤ C := fun v hv => by
    have h1 : |A (Φ' v)| ≤ ‖A‖ * ‖Φ' v‖ := by
      rw [← Real.norm_eq_abs]; exact A.le_opNorm _
    have h2 := mul_le_mul hA (hΦv v hv) (norm_nonneg _) (by nlinarith [norm_nonneg A])
    have h3 : C * radius x * (radius x)⁻¹ = C := by field_simp
    linarith
  have e01 : ‖Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ))‖ = 1 := by
    rw [Complex.equivRealProdCLM_symm_apply]; simp
  have e10 : ‖Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ))‖ = 1 := by
    rw [Complex.equivRealProdCLM_symm_apply]; simp
  have hb0 : baseFlow l x 0 = A (Φ' ((0 : ℝ), (1 : ℝ))) := by
    rw [(baseFlow_stream l x).1, hfd.fderiv]
    simp
  have hb1 : baseFlow l x 1 = -A (Φ' ((1 : ℝ), (0 : ℝ))) := by
    rw [(baseFlow_stream l x).2, hfd.fderiv]
    simp
  fin_cases k
  · show |baseFlow l x 0| ≤ C
    rw [hb0]; exact key _ e01
  · show |baseFlow l x 1| ≤ C
    rw [hb1, abs_neg]; exact key _ e10

lemma radius_reflect (x : Point) : radius (x.1, -x.2) = radius x := by
  simp [radius]

lemma polarAngle_reflect (x : Point) : polarAngle (x.1, -x.2) = polarAngle x := by
  simp [polarAngle, radius_reflect]

lemma baseFlow_bound_on (l : ℝ) {x : Point} (hx : x ∈ baseOpen l) (k : Idx) :
    |baseFlow l x k| ≤ max 1 (matchedConst l) := by
  rcases hx with hx | ⟨⟨hr, hy⟩, hk1, hk2⟩
  · obtain ⟨h0, h1⟩ := baseFlow_disc l hx
    fin_cases k
    · show |baseFlow l x 0| ≤ _; rw [h0]; simp
    · show |baseFlow l x 1| ≤ _; rw [h1]; simp
  have hk1 : Real.log (radius x) ∉ seamXi l := hk1
  have hk2 : polarAngle x ∉ seamTheta l := hk2
  -- the bound in the upper half plane, at a point with the same r and angle
  have up : ∀ x' : Point, 1 < radius x' → 0 < x'.2 → radius x' = radius x →
      polarAngle x' = polarAngle x → ∀ k, |baseFlow l x' k| ≤ matchedConst l := by
    intro x' hr' hy' hrr hθ k
    have hu := abs_x1_lt_radius hy'.ne'
    have hr0 : 0 < radius x' := lt_trans one_pos hr'
    have hq : (Real.log (radius x'), polarAngle x') ∈ strip := by
      refine ⟨Real.log_pos hr', ?_, ?_⟩
      · exact arccos_pos.2 ((div_lt_one hr0).2 hu.2)
      · exact arccos_lt_pi.2 (by rw [lt_div_iff₀ hr0]; linarith [hu.1])
    obtain ⟨hd, -, hD⟩ := (matchedConst_spec l).2 _ hq (by rw [hrr]; exact hk1)
      (by rw [hθ]; exact hk2)
    exact baseFlow_upper l hr' hy' hd hD k
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have hy' : 0 < (x.1, -x.2).2 := by show 0 < -x.2; linarith
    have hs := base_symmetry l (x.1, -x.2) hy'.ne'
    simp only [neg_neg, Prod.mk.eta] at hs
    have b := up (x.1, -x.2) (by rw [radius_reflect]; exact hr) hy' (radius_reflect x)
      (polarAngle_reflect x)
    fin_cases k
    · show |baseFlow l x 0| ≤ _
      rw [hs.1]; exact (b 0).trans (le_max_right _ _)
    · show |baseFlow l x 1| ≤ _
      rw [hs.2, abs_neg]; exact (b 1).trans (le_max_right _ _)
  · exact (up x hr hpos rfl rfl k).trans (le_max_right _ _)

/-- The bound, for every real l. -/
theorem baseField_bounded (l : ℝ) : ∃ B, 0 ≤ B ∧ ∀ x k, |baseField l x k| ≤ B := by
  refine ⟨max 1 (matchedConst l), le_trans zero_le_one (le_max_left _ _), fun x k => ?_⟩
  rw [baseField_apply]
  split_ifs with h
  · exact baseFlow_bound_on l h k
  · rw [abs_zero]; exact le_trans zero_le_one (le_max_left _ _)

/-- An explicit bound: max 1 (matchedConst l). -/
def baseBound (l : ℝ) : ℝ := max 1 (matchedConst l)

lemma baseField_le (l : ℝ) (x : Point) (k : Idx) : |baseField l x k| ≤ baseBound l := by
  rw [baseField_apply]
  split_ifs with h
  · exact baseFlow_bound_on l h k
  · rw [abs_zero]; exact le_trans zero_le_one (le_max_left _ _)

/-! ## The transport operator -/

namespace VK

/-- Transport fields equal dx-a.e. give the same transport operator. -/
theorem transOp_congr_ae (κ : ℝ) [Fact (0 < κ)] {b₁ b₂ : Point → Idx → ℝ} (hb₁ : Measurable b₁)
    (hb₂ : Measurable b₂) {B₁ B₂ : ℝ} (hB₁ : ∀ x k, |b₁ x k| ≤ B₁) (hB₂ : ∀ x k, |b₂ x k| ≤ B₂)
    (h : b₁ =ᵐ[dx] b₂) : transOp κ b₁ hb₁ B₁ hB₁ = transOp κ b₂ hb₂ B₂ hB₂ := by
  have hβ : ∀ x, β κ b₁ hb₁ B₁ hB₁ x = β κ b₂ hb₂ B₂ hB₂ x := by
    intro x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      change β κ b₁ hb₁ B₁ hB₁ (toVκ κ u) = β κ b₂ hb₂ B₂ hB₂ (toVκ κ u)
      rw [β_toVκ, β_toVκ, β₀_apply, β₀_apply]
      change (memLp_bvec hb₁ hB₁ u.lip).toLp _ = (memLp_bvec hb₂ hB₂ u.lip).toLp _
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [h] with y hy
      simp only [bvec, hy]
  ext x
  simp only [transOp, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, hβ]

end VK

/-- The transport field e₁ + C_l (C_l off the seams). -/
def transportField (l : ℝ) : Point → Idx → ℝ := fun x k => e₁ k + baseField l x k

theorem measurable_transportField (l : ℝ) : Measurable (transportField l) :=
  measurable_pi_lambda _ fun k => measurable_const.add
    ((measurable_pi_apply k).comp (measurable_baseField l))

theorem transportField_le (l : ℝ) : ∀ x k, |transportField l x k| ≤ 1 + baseBound l := fun x k => by
  refine (abs_add_le _ _).trans (add_le_add ?_ (baseField_le l x k))
  unfold e₁; split_ifs <;> simp

/-- The base transport block 𝒯(e₁ + C_l) on E₁ = V_κ, κ = `rotKappa 1`. No factor λ_c: the pencil
`pencilL z W = (λ_c/z)𝒦 + μ̂𝒩 + λ_c W` supplies it (paper eq. (pencil): λ_c𝒯(e₁ + C + g)). -/
def baseTransport (l : ℝ) : VK.E₁ →L[ℂ] VK.E₁ :=
  VK.transOp (rotKappa 1) (transportField l) (measurable_transportField l)
    (1 + baseBound l) (transportField_le l)

/-- Any bounded measurable representative of e₁ + C_l gives `baseTransport l`. -/
theorem baseTransport_eq_of_ae (l : ℝ) {b : Point → Idx → ℝ} (hb : Measurable b) {B : ℝ}
    (hB : ∀ x k, |b x k| ≤ B) (h : ∀ᵐ x ∂dx, ∀ k, b x k = e₁ k + baseFlow l x k) :
    baseTransport l = VK.transOp (rotKappa 1) b hb B hB := by
  unfold baseTransport
  refine VK.transOp_congr_ae _ _ _ _ _ ?_
  have h2 : ∀ᵐ x ∂dx, baseField l x = baseFlow l x :=
    ae_restrict_of_ae (baseField_ae_eq l)
  filter_upwards [h, h2] with x hx hx2
  funext k
  simp only [transportField, hx k, hx2]

/-! ## Controls -/

/-- Control (i): at the origin C_l = −e₁, so `baseField` is not identically zero. -/
theorem baseField_origin (l : ℝ) : baseField l (0, 0) 0 = -1 := by
  have h : radius ((0 : ℝ), (0 : ℝ)) < 1 := by simp [radius]
  rw [baseField_apply, if_pos (show ((0 : ℝ), (0 : ℝ)) ∈ baseOpen l from Or.inl h),
    (baseFlow_disc l h).1]

/-- Control (ii), must fail: for the stream x₂·x₂ (unbounded gradient) the a.e. bound is false. -/
theorem control_unbounded :
    ¬ ∃ B : ℝ, ∀ᵐ x ∂(volume : Measure Point), |fderiv ℝ (fun x : Point => x.2 * x.2) x (0, 1)| ≤ B := by
  rintro ⟨B, hB⟩
  have hd : ∀ x : Point, fderiv ℝ (fun x : Point => x.2 * x.2) x (0, 1) = 2 * x.2 := fun x => by
    have h : HasFDerivAt (fun x : Point => x.2 * x.2)
        (x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
      hasFDerivAt_snd.mul hasFDerivAt_snd
    rw [h.fderiv]
    show x.2 * 1 + x.2 * 1 = 2 * x.2
    ring
  have hU : IsOpen {x : Point | |B| + 1 < x.2} := isOpen_lt continuous_const continuous_snd
  have hne : ({x : Point | |B| + 1 < x.2}).Nonempty := ⟨(0, |B| + 2), by simp⟩
  have hpos := hU.measure_pos (volume : Measure Point) hne
  have hnull : volume {x : Point | ¬ |fderiv ℝ (fun x : Point => x.2 * x.2) x (0, 1)| ≤ B} = 0 :=
    ae_iff.1 hB
  have hsub : {x : Point | |B| + 1 < x.2} ⊆
      {x : Point | ¬ |fderiv ℝ (fun x : Point => x.2 * x.2) x (0, 1)| ≤ B} := fun x hx => by
    simp only [mem_setOf_eq, hd, not_le] at hx ⊢
    have : 0 < x.2 := by linarith [abs_nonneg B]
    rw [abs_of_pos (by linarith)]
    linarith [le_abs_self B]
  exact (ne_of_gt hpos) (measure_mono_null hsub hnull)

end Karman.Wake

#print axioms Karman.Wake.measurable_baseFlow
#print axioms Karman.Wake.isOpen_baseOpen
#print axioms Karman.Wake.volume_baseSeam
#print axioms Karman.Wake.baseField_ae_eq
#print axioms Karman.Wake.baseField_bounded
#print axioms Karman.Wake.VK.transOp_congr_ae
#print axioms Karman.Wake.baseTransport
#print axioms Karman.Wake.baseTransport_eq_of_ae
#print axioms Karman.Wake.baseField_origin
#print axioms Karman.Wake.control_unbounded
