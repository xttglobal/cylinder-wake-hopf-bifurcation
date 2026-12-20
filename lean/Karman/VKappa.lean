import Karman.Statement
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.MulAction
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Hilbert space V_κ

The paper (`paper.tex`, "The oscillatory inverse") takes V_κ to be the solenoidal subspace of
H¹₀(Ω)² with ‖v‖² = ‖∇v‖₂² + κ‖v‖₂², κ > 0, complex-valued, Ω = ℝ² minus the closed unit disc.

Here V_κ is the completion of the space of *Lipschitz trial fields* `LipSol f`:
`f : Point → Idx → ℂ` Lipschitz, with compact support, `f x = 0` for every `x ∉ Ω` (so on the
closed unit disc), and divergence `∂₀f₀ + ∂₁f₁ = 0` almost everywhere on Ω. Derivatives are the
repository's `partialD i f x = fderiv ℝ f x (axis i)`; by Rademacher's theorem they are the
true derivative at almost every point (Mathlib's `fderiv` is `0` where `f` is not
differentiable). The form is

  ⟪u, v⟫ = ∫_Ω Σ_{i,k} conj(∂_i u_k) ∂_i v_k + κ ∫_Ω Σ_k conj(u_k) v_k,

integrated over Ω, i.e. against `dx = volume.restrict Ω`, conjugate-linear in the first slot
(Mathlib's convention). Lipschitz fields are admitted, not only smooth ones, so that curls of C¹
piecewise-polynomial streams lie in V_κ without a mollification argument. That this completion
is the solenoidal subspace of H¹₀(Ω)² (density of smooth solenoidal fields on an exterior
domain) is a textbook theorem cited by the lead; it is not proved here.

Two designs were compared.
* (A, chosen) An `InnerProductSpace.Core ℂ` on the trial fields, then
  `UniformSpace.Completion`; Mathlib supplies the inner product and completeness of the
  completion. The form is written exactly as in the paper.
* (B) The closure, inside L²(Ω; ℂ⁶), of the image of the jet map u ↦ (∂_i u_k, √κ u_k);
  completeness comes from a closed submodule. It avoids the `Core` proof but replaces the
  paper's form by an isometric image, which the lead would have to carry.
A was chosen because the form and the norm are then literally the paper's, and the extra work,
definiteness, is a short continuity argument.

The trial fields form a type synonym `TestSol κ` of a submodule of `Point → Idx → ℂ`, so that
the product topology of the function space never meets the norm from the form.
-/

noncomputable section
namespace Karman.Wake
namespace VK
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ComplexConjugate NNReal

/-- Lipschitz trial fields: Lipschitz, compact support, zero off Ω, divergence zero a.e. on Ω. -/
def LipSol (f : Field ℂ) : Prop :=
  (∃ C : ℝ≥0, LipschitzWith C f) ∧ HasCompactSupport f ∧ (∀ x, x ∉ Ω → f x = 0) ∧
  ∀ᵐ x ∂dx, partialD 0 f x 0 + partialD 1 f x 1 = 0

/-- Lebesgue measure on the plane is an additive Haar measure (needed for Rademacher). -/
instance isAddHaar_point : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

variable {f g : Field ℂ}

lemma LipSol.continuous (hf : LipSol f) : Continuous f := by
  obtain ⟨C, hC⟩ := hf.1
  exact hC.continuous

/-- Rademacher. -/
lemma LipSol.ae_diff (hf : LipSol f) : ∀ᵐ x ∂(volume : Measure Point), DifferentiableAt ℝ f x := by
  obtain ⟨C, hC⟩ := hf.1
  exact hC.ae_differentiableAt

lemma partialD_add {x : Point} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Idx) : partialD i (f + g) x = partialD i f x + partialD i g x := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  exact congrArg (fun L => L (axis i)) h

lemma partialD_smul {x : Point} (hf : DifferentiableAt ℝ f x) (c : ℂ) (i : Idx) :
    partialD i (c • f) x = c • partialD i f x := by
  have h := (hf.hasFDerivAt.const_smul c).fderiv
  exact congrArg (fun L => L (axis i)) h

/-- A field and its first derivatives vanish off its topological support. -/
lemma vanish {x : Point} (hx : x ∉ tsupport f) : f x = 0 ∧ ∀ i, partialD i f x = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport hx, fun i => ?_⟩
  have : fderiv ℝ f x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ (mem_support.mpr h))
  simp [partialD, this]

/-- The Lipschitz trial fields, as a ℂ-submodule. -/
def testSub : Submodule ℂ (Field ℂ) where
  carrier := {f | LipSol f}
  zero_mem' := by
    refine ⟨⟨0, LipschitzWith.const 0⟩, HasCompactSupport.zero, fun _ _ => rfl,
      ae_of_all _ fun x => ?_⟩
    simp [partialD]
  add_mem' := by
    intro f g hf hg
    obtain ⟨C, hC⟩ := hf.1
    obtain ⟨D, hD⟩ := hg.1
    refine ⟨⟨C + D, hC.add hD⟩, hf.2.1.add hg.2.1, fun x hx => ?_, ?_⟩
    · simp [hf.2.2.1 x hx, hg.2.2.1 x hx]
    · filter_upwards [ae_restrict_of_ae hf.ae_diff, ae_restrict_of_ae hg.ae_diff, hf.2.2.2,
        hg.2.2.2] with x h1 h2 h3 h4
      rw [partialD_add h1 h2, partialD_add h1 h2]
      simp only [Pi.add_apply]
      linear_combination h3 + h4
  smul_mem' := by
    intro c f hf
    obtain ⟨C, hC⟩ := hf.1
    have hs : support (c • f) ⊆ support f := support_const_smul_subset c f
    refine ⟨⟨‖c‖₊ * C, (lipschitzWith_smul c).comp hC⟩, hf.2.1.mono hs,
      fun x hx => by simp [hf.2.2.1 x hx], ?_⟩
    filter_upwards [ae_restrict_of_ae hf.ae_diff, hf.2.2.2] with x h1 h3
    rw [partialD_smul h1, partialD_smul h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * h3

/-- The trial fields, as a bare type carrying the form below (κ only selects the form). -/
def TestSol (_κ : ℝ) : Type := testSub

instance (κ : ℝ) : AddCommGroup (TestSol κ) := inferInstanceAs (AddCommGroup testSub)
instance (κ : ℝ) : Module ℂ (TestSol κ) := inferInstanceAs (Module ℂ testSub)

/-- The field underlying an element of `TestSol κ`. -/
def TestSol.val {κ : ℝ} (u : TestSol κ) : Field ℂ := (show testSub from u).1

lemma TestSol.lip {κ : ℝ} (u : TestSol κ) : LipSol u.val := (show testSub from u).2

/-- The element of `TestSol κ` given by a trial field. -/
def TestSol.mk (κ : ℝ) (f : Field ℂ) (hf : LipSol f) : TestSol κ :=
  (⟨f, hf⟩ : testSub)

@[simp] lemma TestSol.val_mk (κ : ℝ) (f : Field ℂ) (hf : LipSol f) :
    (TestSol.mk κ f hf).val = f := rfl
@[simp] lemma TestSol.val_add {κ : ℝ} (u v : TestSol κ) : (u + v).val = u.val + v.val := rfl
@[simp] lemma TestSol.val_smul {κ : ℝ} (c : ℂ) (u : TestSol κ) : (c • u).val = c • u.val := rfl
@[simp] lemma TestSol.val_zero {κ : ℝ} : (0 : TestSol κ).val = 0 := rfl

lemma TestSol.ext {κ : ℝ} {u v : TestSol κ} (h : u.val = v.val) : u = v :=
  Subtype.ext (p := fun f => f ∈ testSub) h

/-- The pointwise integrand of the form. -/
def jet (κ : ℝ) (u v : Field ℂ) (x : Point) : ℂ :=
  ∑ i : Idx, ∑ k : Idx, conj (partialD i u x k) * partialD i v x k +
    (κ : ℂ) * ∑ k : Idx, conj (u x k) * v x k

/-- ⟪u, v⟫ = ∫_Ω Σ_{i,k} conj(∂_i u_k) ∂_i v_k + κ ∫_Ω Σ_k conj(u_k) v_k. -/
def form (κ : ℝ) (u v : Field ℂ) : ℂ := ∫ x, jet κ u v x ∂dx

lemma jet_conj (κ : ℝ) (u v : Field ℂ) (x : Point) : conj (jet κ v u x) = jet κ u v x := by
  simp [jet, mul_comm]

lemma jet_add_left (κ : ℝ) {u v : Field ℂ} {x : Point} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (w : Field ℂ) :
    jet κ (u + v) w x = jet κ u w x + jet κ v w x := by
  simp only [jet, partialD_add hu hv, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  ring

lemma jet_smul_left (κ : ℝ) {u : Field ℂ} {x : Point} (hu : DifferentiableAt ℝ u x) (c : ℂ)
    (w : Field ℂ) : jet κ (c • u) w x = conj c * jet κ u w x := by
  simp only [jet, Fin.sum_univ_two, partialD_smul hu, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

lemma jet_self_re (κ : ℝ) (u : Field ℂ) (x : Point) :
    (jet κ u u x).re = ∑ i : Idx, ∑ k : Idx, ‖partialD i u x k‖ ^ 2 +
      κ * ∑ k : Idx, ‖u x k‖ ^ 2 := by
  simp only [jet, Complex.conj_mul']
  simp [Complex.add_re, ← Complex.ofReal_pow]

lemma jet_self_re_ge (κ : ℝ) (u : Field ℂ) (x : Point) :
    κ * ∑ k : Idx, ‖u x k‖ ^ 2 ≤ (jet κ u u x).re := by
  rw [jet_self_re]
  have : 0 ≤ ∑ i : Idx, ∑ k : Idx, ‖partialD i u x k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma jet_self_re_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (u : Field ℂ) (x : Point) :
    0 ≤ (jet κ u u x).re :=
  (mul_nonneg hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (jet_self_re_ge κ u x)

/-! Integrability of the integrand: bounded, measurable, compactly supported pieces. -/

lemma integrable_of_bounded_cpt {h : Point → ℂ} (hm : AEStronglyMeasurable h volume) {C : ℝ}
    (hb : ∀ x, ‖h x‖ ≤ C) {K : Set Point} (hK : IsCompact K) (h0 : ∀ x ∉ K, h x = 0) :
    Integrable h volume := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := K)
    (fun x hx => by by_contra hxK; exact hx (h0 x hxK))]
  exact IntegrableOn.of_bound hK.measure_lt_top hm.restrict C (ae_of_all _ hb)

lemma measurable_partialD (f : Field ℂ) (i k : Idx) : Measurable fun x => partialD i f x k :=
  (measurable_pi_apply k).comp (measurable_fderiv_apply_const ℝ f (axis i))

lemma LipSol.bound_partialD (hf : LipSol f) : ∃ C : ℝ, ∀ i k x, ‖partialD i f x k‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.1
  refine ⟨C * (‖axis 0‖ + ‖axis 1‖), fun i k x => ?_⟩
  have h1 : ‖partialD i f x k‖ ≤ ‖fderiv ℝ f x‖ * ‖axis i‖ :=
    (norm_le_pi_norm _ k).trans (ContinuousLinearMap.le_opNorm _ _)
  have h2 : ‖fderiv ℝ f x‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ hC
  have h3 : ‖axis i‖ ≤ ‖axis 0‖ + ‖axis 1‖ := by
    fin_cases i
    · simp
    · simp
  calc ‖partialD i f x k‖ ≤ ‖fderiv ℝ f x‖ * ‖axis i‖ := h1
    _ ≤ C * (‖axis 0‖ + ‖axis 1‖) :=
      mul_le_mul h2 h3 (norm_nonneg _) C.2

lemma LipSol.bound (hf : LipSol f) : ∃ C : ℝ, ∀ k x, ‖f x k‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2.1.exists_bound_of_continuous hf.continuous
  exact ⟨C, fun k x => (norm_le_pi_norm _ k).trans (hC x)⟩

lemma LipSol.integrable_partialD (hf : LipSol f) (i k : Idx) :
    Integrable (fun x => partialD i f x k) volume := by
  obtain ⟨C, hC⟩ := hf.bound_partialD
  exact integrable_of_bounded_cpt (measurable_partialD f i k).aestronglyMeasurable (hC i k)
    hf.2.1 fun x hx => by simp [(vanish hx).2 i]

lemma LipSol.integrable_comp (hf : LipSol f) (k : Idx) :
    Integrable (fun x => f x k) volume := by
  obtain ⟨C, hC⟩ := hf.bound
  exact integrable_of_bounded_cpt
    ((continuous_apply k).comp hf.continuous).aestronglyMeasurable (hC k) hf.2.1
    fun x hx => by simp [(vanish hx).1]

lemma integrable_jet (κ : ℝ) {u v : Field ℂ} (hu : LipSol u) (hv : LipSol v) :
    Integrable (jet κ u v) dx := by
  obtain ⟨C, hC⟩ := hu.bound_partialD
  obtain ⟨D, hD⟩ := hu.bound
  have h1 : Integrable (fun x => ∑ i : Idx, ∑ k : Idx,
      conj (partialD i u x k) * partialD i v x k) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      (hv.integrable_partialD i k).bdd_mul
        ((Complex.continuous_conj.measurable.comp
          (measurable_partialD u i k)).aestronglyMeasurable)
        (ae_of_all _ fun x => by simpa using hC i k x)
  have h2 : Integrable (fun x => ∑ k : Idx, conj (u x k) * v x k) volume :=
    integrable_finsetSum _ fun k _ =>
      (hv.integrable_comp k).bdd_mul
        ((Complex.continuous_conj.comp
          ((continuous_apply k).comp hu.continuous)).aestronglyMeasurable)
        (ae_of_all _ fun x => by simpa using hD k x)
  exact (h1.add (h2.const_mul (κ : ℂ))).restrict

lemma isOpen_Ω : IsOpen Ω := by
  have : Continuous radius := by unfold radius; fun_prop
  exact isOpen_lt continuous_const this

/-- Definiteness: a trial field with ⟪u, u⟫ = 0 is zero. -/
lemma eq_zero_of_form_self {κ : ℝ} (hκ : 0 < κ) {u : Field ℂ} (hu : LipSol u)
    (h : form κ u u = 0) : u = 0 := by
  have hre : ∫ x, RCLike.re (jet κ u u x) ∂dx = 0 := by
    rw [integral_re (integrable_jet κ hu hu)]
    have h' : ∫ x, jet κ u u x ∂dx = 0 := h
    rw [h']
    simp
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => jet_self_re_nonneg hκ.le u x)
    (integrable_jet κ hu hu).re).1 hre
  have hae' : ∀ᵐ x ∂dx, (jet κ u u x).re = 0 := hae
  have hΩ : ∀ᵐ x ∂volume, x ∈ Ω → u x = 0 := by
    rw [dx, ae_restrict_iff' isOpen_Ω.measurableSet] at hae'
    filter_upwards [hae'] with x hx hxΩ
    have h0 := jet_self_re_ge κ u x
    rw [hx hxΩ] at h0
    have hs : ∑ k : Idx, ‖u x k‖ ^ 2 = 0 := by
      have : 0 ≤ ∑ k : Idx, ‖u x k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hs k
      (Finset.mem_univ k)
    simpa using this
  have hall : u =ᵐ[volume] 0 := by
    filter_upwards [hΩ] with x hx
    by_cases hxΩ : x ∈ Ω
    · exact hx hxΩ
    · exact hu.2.2.1 x hxΩ
  exact (hu.continuous.ae_eq_iff_eq volume continuous_const).1 hall

variable (κ : ℝ) [hκ : Fact (0 < κ)]

/-- The form on the trial fields as an inner product core. -/
instance core : InnerProductSpace.Core ℂ (TestSol κ) where
  inner u v := form κ u.val v.val
  conj_inner_symm u v := by
    simp only [form, ← integral_conj, jet_conj]
  re_inner_nonneg u := by
    simp only [form]
    rw [← integral_re (integrable_jet κ u.lip u.lip)]
    exact integral_nonneg fun x => jet_self_re_nonneg hκ.out.le _ x
  add_left u v w := by
    simp only [form, TestSol.val_add]
    rw [← integral_add (integrable_jet κ u.lip w.lip) (integrable_jet κ v.lip w.lip)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae u.lip.ae_diff, ae_restrict_of_ae v.lip.ae_diff] with x h1 h2
    exact jet_add_left κ h1 h2 _
  smul_left u v c := by
    simp only [form, TestSol.val_smul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae u.lip.ae_diff] with x h1
    exact jet_smul_left κ h1 c _
  definite u h := TestSol.ext (by simpa using eq_zero_of_form_self hκ.out u.lip h)

instance : NormedAddCommGroup (TestSol κ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core κ)

instance : InnerProductSpace ℂ (TestSol κ) :=
  InnerProductSpace.ofCore _

lemma inner_eq (u v : TestSol κ) : inner ℂ u v = form κ u.val v.val := rfl

lemma norm_sq_eq (u : TestSol κ) :
    ‖u‖ ^ 2 = ∫ x, (∑ i : Idx, ∑ k : Idx, ‖partialD i u.val x k‖ ^ 2 +
      κ * ∑ k : Idx, ‖u.val x k‖ ^ 2) ∂dx := by
  rw [@norm_sq_eq_re_inner ℂ, inner_eq, form, ← integral_re (integrable_jet κ u.lip u.lip)]
  exact integral_congr_ae (ae_of_all _ fun x => jet_self_re κ _ x)

/-- The embedding inequality κ ‖v‖²_{L²(Ω)} ≤ ‖v‖²_{V_κ} on the trial fields. -/
lemma l2_sq_le (u : TestSol κ) :
    κ * ∫ x, ∑ k : Idx, ‖u.val x k‖ ^ 2 ∂dx ≤ ‖u‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, inner_eq, form, ← integral_re (integrable_jet κ u.lip u.lip),
    ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (integrable_jet κ u.lip u.lip).re
    (ae_of_all _ fun x => jet_self_re_ge κ _ x)
  exact mul_nonneg hκ.out.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The embedding inequality ‖v‖_{L²(Ω)} ≤ κ^{-1/2} ‖v‖_{V_κ} on the trial fields. -/
lemma l2_le (u : TestSol κ) :
    Real.sqrt (∫ x, ∑ k : Idx, ‖u.val x k‖ ^ 2 ∂dx) ≤ ‖u‖ / Real.sqrt κ := by
  have hk := hκ.out
  rw [le_div_iff₀ (Real.sqrt_pos.2 hk), ← Real.sqrt_mul' _ hk.le, Real.sqrt_le_iff]
  exact ⟨norm_nonneg u, by linarith [l2_sq_le κ u]⟩

/-- V_κ: the completion of the Lipschitz solenoidal trial fields for ‖∇v‖₂² + κ‖v‖₂². -/
def Vκ : Type := UniformSpace.Completion (TestSol κ)

instance : NormedAddCommGroup (Vκ κ) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (TestSol κ)))
instance : InnerProductSpace ℂ (Vκ κ) :=
  inferInstanceAs (InnerProductSpace ℂ (UniformSpace.Completion (TestSol κ)))
instance : CompleteSpace (Vκ κ) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (TestSol κ)))

/-- The inclusion of the trial fields in V_κ. -/
def toVκ (u : TestSol κ) : Vκ κ := (u : UniformSpace.Completion (TestSol κ))

lemma norm_toVκ (u : TestSol κ) : ‖toVκ κ u‖ = ‖u‖ := UniformSpace.Completion.norm_coe u

lemma inner_toVκ (u v : TestSol κ) : inner ℂ (toVκ κ u) (toVκ κ v) = form κ u.val v.val :=
  UniformSpace.Completion.inner_coe u v

/-! ## Satisfiability: an explicit nonzero element of V_κ

The rotated gradient (∂₁ψ, −∂₀ψ) of a smooth bump ψ that is 1 on the sup-norm ball of radius 1/2
about (5, 0) and 0 off the closed sup-norm ball of radius 1 (contained in {4 ≤ x₁ ≤ 6} ⊆ Ω).
Its divergence ∂₀∂₁ψ − ∂₁∂₀ψ vanishes by symmetry of second derivatives. -/

section Nontrivial

/-- The bump. -/
def bump : ContDiffBump ((5 : ℝ), (0 : ℝ)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The stream function ψ. -/
def ψ : Point → ℝ := bump

lemma ψ_c2 : ContDiff ℝ 2 ψ := bump.contDiff

lemma ψ_diff : Differentiable ℝ ψ := ψ_c2.differentiable (by simp)

lemma dψ_c1 : ContDiff ℝ 1 (fderiv ℝ ψ) := ψ_c2.fderiv_right (by norm_num)

/-- The real components of the rotated gradient: (∂₁ψ, −∂₀ψ). -/
def curlComp (k : Idx) : Point → ℝ :=
  if k = 0 then fun x => partialD 1 ψ x else fun x => -partialD 0 ψ x

/-- The rotated gradient of ψ, as a complex field. -/
def curlField : Field ℂ := fun x k => (curlComp k x : ℂ)

lemma partialD_ψ_c1 (i : Idx) : ContDiff ℝ 1 fun x => partialD i ψ x :=
  dψ_c1.clm_apply contDiff_const

lemma curlComp_c1 (k : Idx) : ContDiff ℝ 1 (curlComp k) := by
  fin_cases k
  · simpa [curlComp] using partialD_ψ_c1 1
  · simpa [curlComp] using (partialD_ψ_c1 0).neg

lemma curlField_c1 : ContDiff ℝ 1 curlField :=
  contDiff_pi.2 fun k => Complex.ofRealCLM.contDiff.comp (curlComp_c1 k)

lemma fderiv_ofReal {h : Point → ℝ} {x : Point} (hh : DifferentiableAt ℝ h x) (v : Point) :
    fderiv ℝ (fun y => (h y : ℂ)) x v = (fderiv ℝ h x v : ℂ) := by
  have e := (Complex.ofRealCLM.hasFDerivAt.comp x hh.hasFDerivAt).fderiv
  have hf : (fun y => (h y : ℂ)) = Complex.ofRealCLM ∘ h := by
    funext y; simp
  rw [hf, e]
  simp

lemma partialD_curlField (i k : Idx) (x : Point) :
    partialD i curlField x k = (fderiv ℝ (curlComp k) x (axis i) : ℂ) := by
  have hc : ∀ k, DifferentiableAt ℝ (curlComp k) x := fun k =>
    (curlComp_c1 k).differentiable (by simp) x
  have hd : ∀ k, DifferentiableAt ℝ (fun y => (curlComp k y : ℂ)) x := fun k =>
    (Complex.ofRealCLM.differentiableAt.comp x (hc k) :)
  unfold partialD curlField
  rw [fderiv_pi hd]
  simp only [ContinuousLinearMap.pi_apply]
  exact fderiv_ofReal (hc k) _

lemma curlField_div (x : Point) :
    partialD 0 curlField x 0 + partialD 1 curlField x 1 = 0 := by
  have hdd : DifferentiableAt ℝ (fderiv ℝ ψ) x := dψ_c1.differentiable (by simp) x
  have hsym := (ψ_c2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have key : ∀ i j : Idx, fderiv ℝ (fun y => partialD j ψ y) x (axis i) =
      fderiv ℝ (fderiv ℝ ψ) x (axis i) (axis j) := by
    intro i j
    unfold partialD
    rw [fderiv_clm_apply hdd (differentiableAt_const (axis j))]
    simp
  rw [partialD_curlField, partialD_curlField]
  simp only [curlComp, if_neg (by decide : (1 : Idx) ≠ 0), ↓reduceIte, fderiv_fun_neg,
    ContinuousLinearMap.neg_apply, key]
  rw [hsym (axis 0) (axis 1)]
  simp

lemma ball_sub_Ω : Metric.closedBall ((5 : ℝ), (0 : ℝ)) 1 ⊆ Ω := by
  intro x hx
  rw [Metric.mem_closedBall, Prod.dist_eq] at hx
  have h1 : dist x.1 5 ≤ 1 := (le_max_left _ _).trans hx
  rw [Real.dist_eq, abs_le] at h1
  show 1 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
  rw [Real.lt_sqrt (by norm_num)]
  nlinarith [sq_nonneg x.2]

lemma curlField_zero_of {x : Point} (h : fderiv ℝ ψ x = 0) : curlField x = 0 := by
  funext k
  fin_cases k <;> simp [curlField, curlComp, partialD, h]

lemma tsupport_curlField : tsupport curlField ⊆ tsupport ψ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra hxs
  refine hx (curlField_zero_of ?_)
  by_contra h
  exact hxs (support_fderiv_subset ℝ (mem_support.mpr h))

lemma curlField_lipSol : LipSol curlField := by
  have hsub : tsupport curlField ⊆ Ω := tsupport_curlField.trans
    ((bump.tsupport_eq).le.trans ball_sub_Ω)
  have hcs : HasCompactSupport curlField :=
    IsCompact.of_isClosed_subset bump.hasCompactSupport (isClosed_tsupport _) tsupport_curlField
  refine ⟨ContDiff.lipschitzWith_of_hasCompactSupport hcs curlField_c1 (by simp), hcs,
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hsub h),
    ae_of_all _ curlField_div⟩

lemma clm_eq_zero_of_axes {L : Point →L[ℝ] ℝ} (h0 : L (axis 0) = 0) (h1 : L (axis 1) = 0) :
    L = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • axis 0 + v.2 • axis 1 := by
    ext <;> simp [axis]
  rw [hv, map_add, map_smul, map_smul, h0, h1]
  simp

lemma curlField_ne_zero : curlField ≠ 0 := by
  intro h
  have hz : ∀ x, fderiv ℝ ψ x = 0 := by
    intro x
    have e0 := congrFun (congrFun h x) 0
    have e1 := congrFun (congrFun h x) 1
    simp [curlField, curlComp] at e0 e1
    exact clm_eq_zero_of_axes e1 e0
  have hconst := is_const_of_fderiv_eq_zero ψ_diff hz ((5 : ℝ), (0 : ℝ)) ((10 : ℝ), (0 : ℝ))
  have hc : ψ ((5 : ℝ), (0 : ℝ)) = 1 :=
    bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [bump]))
  have hf : ψ ((10 : ℝ), (0 : ℝ)) = 0 := by
    apply bump.zero_of_le_dist
    simp [bump, Prod.dist_eq, Real.dist_eq]
    norm_num
  rw [hc, hf] at hconst
  norm_num at hconst

/-- The rotated gradient of the bump, as an element of the trial space. -/
def curlElem : TestSol κ := TestSol.mk κ curlField curlField_lipSol

/-- Satisfiability control: V_κ has a nonzero element. -/
theorem curlElem_ne_zero : toVκ κ (curlElem κ) ≠ 0 := by
  intro h
  have h1 : ‖curlElem κ‖ = 0 := by rw [← norm_toVκ, h, norm_zero]
  have h2 : curlElem κ = 0 := norm_eq_zero.1 h1
  have h3 := congrArg TestSol.val h2
  simp only [curlElem, TestSol.val_mk, TestSol.val_zero] at h3
  exact curlField_ne_zero h3

instance : Nontrivial (Vκ κ) := ⟨⟨_, 0, curlElem_ne_zero κ⟩⟩

end Nontrivial

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.core
#print axioms Karman.Wake.VK.instInnerProductSpaceComplexVκ
#print axioms Karman.Wake.VK.instCompleteSpaceVκ
#print axioms Karman.Wake.VK.instNormedAddCommGroupVκ
#print axioms Karman.Wake.VK.l2_le
#print axioms Karman.Wake.VK.curlElem_ne_zero
#print axioms Karman.Wake.VK.instNontrivialVκ
