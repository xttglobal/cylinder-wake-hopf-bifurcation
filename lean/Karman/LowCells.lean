import Karman.CellSum
import Karman.ParitySplit
import Karman.RotWire
import Karman.BaseLipGlobal
import Karman.BaseKnotFacts
import Karman.BaseSymmetry

/-! # The lower clause of `Freq.lowCore k` / `Freq.rotCore` from the per-cell certified premise

Spec: `../notes/lean/cell-sum-spec.md`, "Module 3". Log: `../notes/lean/low-cells/log.md`.

1. The symbol `symK cc η lm k x = (cc·κ_k − δ_k·ω_P(k) + lm)·I − mat(e₁ + C(λ_c))(x)` with the program's doubles
   (ω_P(k) = fl(k·fl(8.5561)) = k·fl(8.5561) exactly for k ≤ 12), its symmetry, measurability, global bound and
   reflection covariance `symK(x₁, −x₂) = S·symK(x)·S`, S = diag(1, −1).
2. `upper_eq`: lp((0, ∞) × [0, π]) = Ω ∩ {x₂ ≥ 0}; `split_refl`: ∫_Ω G = ∫_{Uh} G + ∫_{Uh} G(x₁, −x₂).
3. `trial_cells`: on a trial field u, ∫_Ω ⟨u, N u⟩ ≤ rows(u) + rows(R̃u) + lim‖∇u‖² + Γ‖u‖₂² (`cell_sum` on u and on
   R̃u = `reflY u`).
4. The moments as L² pairings with bounded compactly supported weights (`wtL`, `inner_wtL`).
5. `Table`, `Table.OK` (the cell premise on Lean objects), Λ = (Λ₀ w, Λ₀(reflV w)) (`lam1`), continuous linear.
6. `cells_lower_V`: (A − Γ)‖ι w‖² − lim‖γ w‖² − ‖Λ w‖² ≤ ∫_Ω q(x, ι w) on all of V_κ (closed condition).
7. `lower_of_cells`: with `drift_strain_lower`, `grad_mass_rot`, `norm_sq_split`, the rotated lower form of
   `centreK k` for generic program constants.
8. `lowCore_lower_of_cells` (2 ≤ k ≤ 11; reserves .0099, .0039) and `rotCore_lower_of_cells` (k = 12; .0099, .0079)
   with the program doubles; `far_of_radius`, `exp_mesh_end` for the far premise in radius form.
No parity sectors are needed: Λ carries the rows of w and of its reflection, so the lower form holds on all of HSK k.
Open: building a `Table` from `CellData.CellFile`/`MeshFile` and discharging `Table.OK` from the dumped records (the
(b) premise `CellCertified` of the spec), with `ProjPoincare m (MUP m)` for m ≥ 2 inside `CellCert.Valid`.
Control: `controls/LowCellsFail.lean` (two must-fail errors: the uncut mass reserve .004, and .0041 by the same proof).
-/

noncomputable section
namespace Karman.Wake
namespace LowCells
open MeasureTheory Set Real Filter
open scoped ComplexConjugate NNReal
open VK VK.DriftStrain

/-! ## 1. The symbol -/

/-- The program's double `FREQ = fl(8.5561)` (`tools/closing.py` l. 12), exactly. -/
def freqP : ℝ := (602082012058511 / 70368744177664 : ℚ)

/-- ω_P(k) = fl(k·FREQ); for k ≤ 12 the product is exact in double precision (numerator `k·602082012058511 < 2^53`),
so ω_P(k) = k·FREQ (table in the log). -/
def omP (k : ℕ) : ℝ := (k : ℝ) * freqP

/-- The frequency-k cell symbol of `cells.py:parameters(k)`:
`N_k(x) = (cc·κ_k − δ_k·ω_P + lm)·I − mat(e₁ + C(λ_c), λ_c, δ_k, η)(x)`. -/
def symK (cc η lm : ℝ) (k : ℕ) (x : Point) : Matrix Idx Idx ℝ := fun i j =>
  (cc * Freq.kapK k - rotDelta k * omP k + lm) * (if i = j then 1 else 0) -
    mat (centreField LC) LC (rotDelta k) η x i j

/-- The scalar part `A = cc·κ_k − δ_k·ω_P + lm`. -/
def aK (cc lm : ℝ) (k : ℕ) : ℝ := cc * Freq.kapK k - rotDelta k * omP k + lm

lemma symK_apply (cc η lm : ℝ) (k : ℕ) (x : Point) (i j : Idx) :
    symK cc η lm k x i j = aK cc lm k * (if i = j then 1 else 0) -
      mat (centreField LC) LC (rotDelta k) η x i j := rfl

lemma symK_symm (cc η lm : ℝ) (k : ℕ) (x : Point) (i j : Idx) :
    symK cc η lm k x i j = symK cc η lm k x j i := by
  simp only [symK, mat, strain]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

lemma symK_meas (cc η lm : ℝ) (k : ℕ) (i j : Idx) :
    Measurable fun x => symK cc η lm k x i j :=
  measurable_const.sub (meas_mat _ (measurable_centreB LC) _ _ _ i j)

lemma symK_bound (cc η lm : ℝ) (k : ℕ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ x i j, |symK cc η lm k x i j| ≤ C := by
  obtain ⟨-, ⟨B, hB⟩, ⟨Kb, hKb⟩, -, -⟩ := centreField_props Base.radialKnotsData
    Base.angularKnotsData Base.wallKnotData Base.axisKnotData LC
  have hc : (0 : ℝ) ≤ LC := by norm_num [LC]
  have hδ : 0 ≤ rotDelta k := Freq.rotDelta_nonneg k
  refine ⟨|aK cc lm k| + cM Kb B LC (rotDelta k) η, fun x i j => ?_⟩
  rw [symK_apply]
  have h1 := abs_mat_le (centreField LC) hKb hB hc hδ hη x i j
  have h2 : |aK cc lm k * (if i = j then (1 : ℝ) else 0)| ≤ |aK cc lm k| := by
    split_ifs <;> simp
  calc |aK cc lm k * (if i = j then (1 : ℝ) else 0) - mat (centreField LC) LC (rotDelta k) η x i j|
      ≤ |aK cc lm k * (if i = j then (1 : ℝ) else 0)| + |mat (centreField LC) LC (rotDelta k) η x i j| :=
        abs_sub _ _
    _ ≤ _ := add_le_add h2 h1

/-! ### Reflection covariance -/

/-- The real sign of the k-th component under (x₁, x₂) ↦ (x₁, −x₂). -/
def sgn (k : Idx) : ℝ := if k = 0 then 1 else -1

@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] lemma sgn_one : sgn 1 = -1 := by simp [sgn]

lemma sgn_mul_self (k : Idx) : sgn k * sgn k = 1 := by
  revert k; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp

/-- v ↦ (v₀, −v₁) on ℝ². -/
def sgnLin : (Idx → ℝ) →ₗ[ℝ] (Idx → ℝ) where
  toFun v k := sgn k * v k
  map_add' v w := by funext k; simp only [Pi.add_apply, mul_add]
  map_smul' r v := by funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- v ↦ (v₀, −v₁) on ℝ², as a continuous linear equivalence. -/
def sgnE : (Idx → ℝ) ≃L[ℝ] (Idx → ℝ) :=
  (LinearEquiv.ofInvolutive sgnLin (fun v => by
    funext k
    show sgn k * (sgn k * v k) = v k
    rw [← mul_assoc, sgn_mul_self, one_mul])).toContinuousLinearEquiv

@[simp] lemma sgnE_apply (v : Idx → ℝ) (k : Idx) : sgnE v k = sgn k * v k := rfl

lemma centreField_cont : Continuous (centreField LC) := by
  obtain ⟨-, -, ⟨Kb, hKb⟩, -, -⟩ := centreField_props Base.radialKnotsData
    Base.angularKnotsData Base.wallKnotData Base.axisKnotData LC
  exact hKb.continuous

/-- **The centre field is symmetric at every point**: b(x₁, −x₂) = S b(x) (`base_symmetry` off the axis, continuity
on it). -/
theorem centreField_refl : (fun x => centreField LC (rYL x)) = fun x => sgnE (centreField LC x) := by
  have hd : Dense ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := dense_univ.prod (dense_compl_singleton 0)
  refine Continuous.ext_on hd (centreField_cont.comp rYL.continuous)
    (sgnE.continuous.comp centreField_cont) fun x hx => ?_
  have hx2 : x.2 ≠ 0 := hx.2
  obtain ⟨s0, s1⟩ := base_symmetry LC x hx2
  funext k
  revert k
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · show e₁ 0 + baseFlow LC (x.1, -x.2) 0 = sgn 0 * (e₁ 0 + baseFlow LC x 0)
    rw [s0, sgn_zero, one_mul]
  · show e₁ 1 + baseFlow LC (x.1, -x.2) 1 = sgn 1 * (e₁ 1 + baseFlow LC x 1)
    rw [s1]; simp [e₁]

lemma centreField_refl_apply (x : Point) (k : Idx) :
    centreField LC (rYL x) k = sgn k * centreField LC x k :=
  congrFun (congrFun centreField_refl x) k

/-- ∂ᵢb_k(x₁, −x₂) = s_i s_k ∂ᵢb_k(x), everywhere. -/
lemma partialD_centre_refl (i k : Idx) (x : Point) :
    partialD i (centreField LC) (rYL x) k = sgn i * sgn k * partialD i (centreField LC) x k := by
  have h := congrArg (fun f : Point → Idx → ℝ => fderiv ℝ f x) centreField_refl
  have e1 : (fun x => centreField LC (rYL x)) = centreField LC ∘ rYL := rfl
  have e2 : (fun x => sgnE (centreField LC x)) = sgnE ∘ centreField LC := rfl
  rw [e1, e2, rYL.comp_right_fderiv, sgnE.comp_fderiv] at h
  have hv := congrArg (fun L : Point →L[ℝ] (Idx → ℝ) => L (axis i) k) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, sgnE_apply] at hv
  unfold partialD
  revert i; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · intro hv; rw [rYL_axis0] at hv; rw [hv, sgn_zero, one_mul]
  · intro hv
    rw [rYL_axis1, map_neg, Pi.neg_apply] at hv
    rw [sgn_one]; linarith

lemma mat_refl (δ η : ℝ) (x : Point) (k i : Idx) :
    mat (centreField LC) LC δ η (rYL x) k i = sgn k * sgn i * mat (centreField LC) LC δ η x k i := by
  have hc : curlB (centreField LC) (rYL x) = -curlB (centreField LC) x := by
    simp only [curlB, partialD_centre_refl, sgn_zero, sgn_one]; ring
  have hsc : sc (centreField LC) LC δ η (rYL x) = sc (centreField LC) LC δ η x := by
    simp only [sc, hc, abs_neg, centreField_refl_apply, sgn_zero, sgn_one]; ring
  simp only [mat, strain, hsc, partialD_centre_refl]
  revert k i; refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
    simp <;> ring

/-- **Reflection covariance of the symbol**: N(x₁, −x₂)_{ij} = s_i s_j N(x)_{ij}. -/
theorem symK_refl (cc η lm : ℝ) (k : ℕ) (x : Point) (i j : Idx) :
    symK cc η lm k (rYL x) i j = sgn i * sgn j * symK cc η lm k x i j := by
  rw [symK_apply, symK_apply, mat_refl]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, sgn_mul_self]; ring
  · rw [if_neg h]; ring


/-! ## 2. The upper half of Ω and the reflection split -/

/-- The inverse of `lp` on the strip: x ↦ (log |x|, arg x). -/
def lpinv (x : Point) : ℝ × ℝ := (Real.log (radius x), Complex.arg ⟨x.1, x.2⟩)

lemma radius_lp (q : ℝ × ℝ) : radius (LogPolar.lp q) = exp q.1 := by
  unfold radius LogPolar.lp
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (exp_pos _).le]

lemma lpinv_lp {q : ℝ × ℝ} (hq : q ∈ LogPolar.strip) : lpinv (LogPolar.lp q) = q := by
  obtain ⟨-, h⟩ := hq
  refine Prod.ext ?_ ?_
  · show Real.log (radius (LogPolar.lp q)) = q.1
    rw [radius_lp, Real.log_exp]
  · show Complex.arg ⟨exp q.1 * cos q.2, exp q.1 * sin q.2⟩ = q.2
    have e : (⟨exp q.1 * cos q.2, exp q.1 * sin q.2⟩ : ℂ) =
        ((exp q.1 : ℝ) : ℂ) * ((cos q.2 : ℝ) + (sin q.2 : ℝ) * Complex.I) :=
      Complex.ext (by simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
        (by simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
    rw [e, Complex.arg_real_mul _ (exp_pos _), Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I h

lemma radius_eq_norm (x : Point) : radius x = ‖(⟨x.1, x.2⟩ : ℂ)‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; rfl

lemma lp_lpinv {x : Point} (hx : 0 < radius x) : LogPolar.lp (lpinv x) = x := by
  have h1 := Complex.norm_mul_cos_arg (⟨x.1, x.2⟩ : ℂ)
  have h2 := Complex.norm_mul_sin_arg (⟨x.1, x.2⟩ : ℂ)
  rw [← radius_eq_norm] at h1 h2
  refine Prod.ext ?_ ?_
  · show exp (Real.log (radius x)) * cos (Complex.arg ⟨x.1, x.2⟩) = x.1
    rw [exp_log hx]; exact h1
  · show exp (Real.log (radius x)) * sin (Complex.arg ⟨x.1, x.2⟩) = x.2
    rw [exp_log hx]; exact h2

/-- The closed upper half of Ω. -/
def Uh : Set Point := {x : Point | 0 ≤ x.2} ∩ Ω

/-- **`lp((0, ∞) × [0, π])` is the closed upper half of Ω.** -/
theorem upper_eq : LogPolar.lp '' (Ioi 0 ×ˢ Icc 0 π) = Uh := by
  ext x
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · show 0 ≤ exp q.1 * sin q.2
      exact mul_nonneg (exp_pos _).le (sin_nonneg_of_nonneg_of_le_pi hq2.1 hq2.2)
    · show 1 < radius (LogPolar.lp q)
      rw [radius_lp, ← Real.exp_zero]; exact Real.exp_lt_exp.2 hq1
  · rintro ⟨h2, hΩ⟩
    have hΩ' : 1 < radius x := hΩ
    refine ⟨lpinv x, ⟨?_, ?_, Complex.arg_le_pi _⟩, lp_lpinv (by linarith)⟩
    · exact Real.log_pos hΩ'
    · exact Complex.arg_nonneg_iff.2 h2

lemma measurableSet_Uh : MeasurableSet Uh :=
  (measurableSet_le measurable_const measurable_snd).inter isOpen_Ω.measurableSet

/-- **The reflection split**: ∫_Ω G = ∫_{Uh} G + ∫_{Uh} G(x₁, −x₂). -/
theorem split_refl {G : Point → ℝ} (hG : Integrable G dx) :
    ∫ x, G x ∂dx = (∫ x in Uh, G x) + ∫ x in Uh, G (rYL x) := by
  have hH : MeasurableSet {x : Point | 0 ≤ x.2} := measurableSet_le measurable_const measurable_snd
  have hP : MeasurableSet {x : Point | 0 < x.2} := measurableSet_lt measurable_const measurable_snd
  rw [← integral_add_compl hH hG]
  have hoff : ∀ᵐ x ∂dx, x.2 ≠ 0 :=
    ae_restrict_of_ae <| (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae
      ((volume : Measure ℝ).ae_ne 0)
  have hae : ({x : Point | 0 < x.2} : Set Point) =ᵐ[dx] {x : Point | 0 ≤ x.2} := by
    filter_upwards [hoff] with x hx
    change (0 < x.2) = (0 ≤ x.2)
    exact propext ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hx)⟩
  have e1 : ∫ x in {x : Point | 0 ≤ x.2}, G x ∂dx = ∫ x in Uh, G x := by
    rw [dx, Measure.restrict_restrict hH]; rfl
  have e2 : ∫ x in {x : Point | 0 ≤ x.2}ᶜ, G x ∂dx = ∫ x in Uh, G (rYL x) := by
    calc ∫ x in {x : Point | 0 ≤ x.2}ᶜ, G x ∂dx
        = ∫ x, ({x : Point | 0 ≤ x.2}ᶜ).indicator G x ∂dx := (integral_indicator hH.compl).symm
      _ = ∫ x, ({x : Point | 0 ≤ x.2}ᶜ).indicator G (rYL x) ∂dx := (integral_comp_rYL _).symm
      _ = ∫ x, ({x : Point | 0 < x.2}).indicator (fun x => G (rYL x)) x ∂dx := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_setOf_eq, rYL_apply, neg_nonneg,
            not_le]
      _ = ∫ x in {x : Point | 0 < x.2}, G (rYL x) ∂dx := integral_indicator hP
      _ = ∫ x in {x : Point | 0 ≤ x.2}, G (rYL x) ∂dx := setIntegral_congr_set hae
      _ = ∫ x in Uh, G (rYL x) := by rw [dx, Measure.restrict_restrict hH]; rfl
  rw [e1, e2]

/-! ## 3. The cell sum on trial fields, over the whole of Ω -/

lemma qf_symK_refl (cc η lm : ℝ) (k : ℕ) (u : Field ℂ) (x : Point) :
    LogPolar.qf (symK cc η lm k (rYL x)) (u (rYL x)) = LogPolar.qf (symK cc η lm k x) (reflY u x) := by
  simp only [LogPolar.qf, Fin.sum_univ_two, symK_refl, reflY_apply, ySgn_zero, ySgn_one, sgn_zero,
    sgn_one, map_mul, map_neg, map_one, one_mul, neg_mul, mul_neg, neg_neg, Complex.neg_re]

lemma gradSq_refl (u : Field ℂ) (x : Point) :
    LogPolar.gradSq (reflY u) x = LogPolar.gradSq u (rYL x) := by
  simp only [LogPolar.gradSq, Fin.sum_univ_two, partialD_reflY, ySgn_zero, ySgn_one, one_mul, neg_mul,
    norm_neg]

lemma nsq_refl (u : Field ℂ) (x : Point) : LogPolar.nsq (reflY u x) = LogPolar.nsq (u (rYL x)) := by
  simp only [LogPolar.nsq, Fin.sum_univ_two, reflY_apply, ySgn_zero, ySgn_one, one_mul, neg_mul,
    norm_neg]

/-- `|⟨z, A z⟩| ≤ 2C|z|²` when `|A_ij| ≤ C`. -/
lemma abs_qf_le_nsq {A : Matrix Idx Idx ℝ} {C : ℝ} (hA : ∀ i j, |A i j| ≤ C) (z : Idx → ℂ) :
    |LogPolar.qf A z| ≤ 2 * C * LogPolar.nsq z := by
  have ht : ∀ i j, |A i j * (conj (z i) * z j).re| ≤ C * ((‖z i‖ ^ 2 + ‖z j‖ ^ 2) / 2) := fun i j => by
    rw [abs_mul]
    have hC : 0 ≤ C := (abs_nonneg _).trans (hA i j)
    refine mul_le_mul (hA i j) ?_ (abs_nonneg _) hC
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖z i‖ - ‖z j‖)]
  simp only [LogPolar.qf, LogPolar.nsq, Fin.sum_univ_two]
  have a1 := abs_le.1 (ht 0 0)
  have a2 := abs_le.1 (ht 0 1)
  have a3 := abs_le.1 (ht 1 0)
  have a4 := abs_le.1 (ht 1 1)
  exact abs_le.2 ⟨by linarith [a1.1, a2.1, a3.1, a4.1], by linarith [a1.2, a2.2, a3.2, a4.2]⟩

section Trial
variable {u : Field ℂ} (hu : LipSol u)
include hu

lemma integrable_nsq : Integrable (fun x => LogPolar.nsq (u x)) dx := by
  refine ((memLp_vec hu).integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun x => ?_)
  simp only [EuclideanSpace.norm_sq_eq, vec_apply, LogPolar.nsq]

lemma integrable_gradSq : Integrable (LogPolar.gradSq u) dx := by
  refine ((memLp_gvec hu).integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun x => ?_)
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, gvec_apply, LogPolar.gradSq]

lemma integrable_qf {N : Point → Matrix Idx Idx ℝ} (hNm : ∀ i j, Measurable fun x => N x i j)
    {C : ℝ} (hNb : ∀ x i j, |N x i j| ≤ C) : Integrable (fun x => LogPolar.qf (N x) (u x)) dx := by
  have hwc : ∀ k, Continuous fun x => u x k := fun k => (continuous_apply k).comp hu.continuous
  have hm : Measurable fun x => LogPolar.qf (N x) (u x) := by
    simp only [LogPolar.qf]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hNm i j).mul (Complex.continuous_re.comp
        ((Complex.continuous_conj.comp (hwc i)).mul (hwc j))).measurable
  refine Integrable.mono' ((integrable_nsq hu).const_mul (2 * C)) hm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_qf_le_nsq (hNb x) (u x)

end Trial

/-- The row terms of the cells for a field `w`. -/
def rowsum {nc : ℕ} (bx bt : ℕ → ℝ) (box : Fin nc → LogPolar.CellBox) (kind : Fin nc → Bool)
    (cert : Fin nc → LogPolar.CellCert) (w : Point → Idx → ℂ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c => kind c = true),
    LogPolar.obsSq (cert c).Y (LogPolar.momC (LogPolar.boxXi bx (box c)) (LogPolar.boxA bx (box c))
      (LogPolar.boxTh bt (box c)) (LogPolar.boxB bt (box c)) (cert c).m₁ (cert c).m₂ w)

/-- **The cell sum over Ω on trial fields**: `cell_sum` on u and on its reflection R̃u. -/
theorem trial_cells (κ : ℝ) [Fact (0 < κ)] (cc η lm : ℝ) (k : ℕ) (hη : 0 < η)
    {nx nt nc : ℕ} (bx bt : ℕ → ℝ) (hbx : ∀ i < nx, bx i < bx (i + 1))
    (hbt : ∀ j < nt, bt j < bt (j + 1)) (hbx0 : bx 0 = 0) (hbt0 : bt 0 = 0) (hbtn : bt nt = π)
    (box : Fin nc → LogPolar.CellBox)
    (hbox : ∀ c, (box c).i0 < (box c).i1 ∧ (box c).i1 ≤ nx ∧ (box c).j0 < (box c).j1 ∧
      (box c).j1 ≤ nt)
    (hcover : ∀ i < nx, ∀ j < nt, (Finset.univ.filter fun c => (box c).Mem i j).card = 1)
    (hfar : ∀ q ∈ Ici (bx nx) ×ˢ Icc 0 π, ∀ z : Idx → ℝ,
      LogPolar.rqf (symK cc η lm k (LogPolar.lp q)) z ≤ 0)
    (kind : Fin nc → Bool) (cert : Fin nc → LogPolar.CellCert) {lim Γ : ℝ} (hlim : 0 ≤ lim)
    (hΓ : 0 ≤ Γ)
    (h0 : ∀ c, kind c = false → ∀ q ∈ LogPolar.cellRect bx bt (box c), ∀ z : Idx → ℝ,
      LogPolar.rqf (LogPolar.Ntil (symK cc η lm k) q) z ≤ 0)
    (h1 : ∀ c, kind c = true → (cert c).Valid (symK cc η lm k) (LogPolar.boxXi bx (box c))
      (LogPolar.boxA bx (box c)) (LogPolar.boxTh bt (box c)) (LogPolar.boxB bt (box c)) lim Γ)
    (u : TestSol κ) :
    ∫ x, LogPolar.qf (symK cc η lm k x) (u.val x) ∂dx ≤
      rowsum bx bt box kind cert u.val + rowsum bx bt box kind cert (reflY u.val) +
        lim * ‖γ₀ κ u‖ ^ 2 + Γ * ‖ι₀ κ u‖ ^ 2 := by
  have hu := u.lip
  have hr := hu.reflY
  obtain ⟨⟨K, hK⟩, hcs, -, -⟩ := hu
  obtain ⟨⟨K', hK'⟩, hcs', -, -⟩ := hr
  obtain ⟨C, hC⟩ := symK_bound cc η lm k hη
  have cs1 := LogPolar.cell_sum bx bt hbx hbt hbx0 hbt0 hbtn box hbox hcover (symK_meas cc η lm k)
    (symK_symm cc η lm k) hC hfar kind cert hlim hΓ h0 h1 hK hcs
  have cs2 := LogPolar.cell_sum bx bt hbx hbt hbx0 hbt0 hbtn box hbox hcover (symK_meas cc η lm k)
    (symK_symm cc η lm k) hC hfar kind cert hlim hΓ h0 h1 hK' hcs'
  rw [upper_eq] at cs1 cs2
  have eF := split_refl (integrable_qf u.lip (symK_meas cc η lm k) hC)
  have eG := split_refl (integrable_gradSq u.lip)
  have eN := split_refl (integrable_nsq u.lip)
  simp only [qf_symK_refl, ← gradSq_refl, ← nsq_refl] at eF eG eN
  have hγ : ‖γ₀ κ u‖ ^ 2 = ∫ x, LogPolar.gradSq u.val x ∂dx := by rw [γ₀_apply, norm_γ₀ₗ_sq]; rfl
  have hι : ‖ι₀ κ u‖ ^ 2 = ∫ x, LogPolar.nsq (u.val x) ∂dx := by rw [ι₀_apply, norm_ι₀ₗ_sq]; rfl
  rw [eF, hγ, hι, eG, eN]
  unfold rowsum
  linarith


/-! ## 4. The moments as L² pairings -/

lemma measurable_lpinv : Measurable lpinv := by
  have hr : Continuous radius := by unfold radius; fun_prop
  have e : (fun x : Point => (⟨x.1, x.2⟩ : ℂ)) = fun x => (x.1 : ℂ) + (x.2 : ℂ) * Complex.I :=
    funext fun x => Complex.mk_eq_add_mul_I x.1 x.2
  have hc : Continuous fun x : Point => (⟨x.1, x.2⟩ : ℂ) := by rw [e]; fun_prop
  exact (Real.measurable_log.comp hr.measurable).prodMk (Complex.measurable_arg.comp hc.measurable)

section Weight
variable (ξ₀ a θ₀ b : ℝ) (m₁ m₂ : ℕ) (ix : Fin (LogPolar.cellDim m₁ m₂))

/-- The cell `Q` in (ξ, θ). -/
abbrev cellQ : Set (ℝ × ℝ) := Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)

/-- The weight in (ξ, θ): `e^{-2ξ} L_ix(ξ, θ)`. -/
def wtQ (q : ℝ × ℝ) : EuclideanSpace ℂ Idx :=
  WithLp.toLp 2 (fun i => ((exp (-(2 * q.1)) * LogPolar.cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ))

lemma continuous_wtQ : Continuous (wtQ ξ₀ a θ₀ b m₁ m₂ ix) := by
  unfold wtQ
  refine (PiLp.continuous_toLp 2 (fun _ : Idx => ℂ)).comp (continuous_pi fun i => ?_)
  exact Complex.continuous_ofReal.comp ((continuous_exp.comp (continuous_const.mul continuous_fst).neg).mul
    (LogPolar.continuous_cellL _ _ _ _ _ _ ix i))

/-- The weight of the moment `m_ix` on the plane: `1_{lp Q}(x) e^{-2ξ(x)} L_ix(lp⁻¹ x)`. -/
def wtF : Point → EuclideanSpace ℂ Idx :=
  (LogPolar.lp '' cellQ ξ₀ a θ₀ b).indicator fun x => wtQ ξ₀ a θ₀ b m₁ m₂ ix (lpinv x)

lemma isCompact_imQ : IsCompact (LogPolar.lp '' cellQ ξ₀ a θ₀ b) :=
  (isCompact_Icc.prod isCompact_Icc).image LogPolar.continuous_lp

lemma memLp_wtF (hθ₀ : -π < θ₀) (hθ₁ : θ₀ + b ≤ π) : MemLp (wtF ξ₀ a θ₀ b m₁ m₂ ix) 2 dx := by
  have hS := isCompact_imQ ξ₀ a θ₀ b
  have hSm : MeasurableSet (LogPolar.lp '' cellQ ξ₀ a θ₀ b) := hS.isClosed.measurableSet
  have hQs : cellQ ξ₀ a θ₀ b ⊆ LogPolar.strip := fun q hq =>
    ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (cellQ ξ₀ a θ₀ b)).exists_bound_of_continuousOn
    (continuous_wtQ ξ₀ a θ₀ b m₁ m₂ ix).continuousOn
  unfold wtF
  rw [memLp_indicator_iff_restrict hSm]
  haveI : IsFiniteMeasure (dx.restrict (LogPolar.lp '' cellQ ξ₀ a θ₀ b)) := by
    refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
    calc dx (LogPolar.lp '' cellQ ξ₀ a θ₀ b) ≤ volume (LogPolar.lp '' cellQ ξ₀ a θ₀ b) :=
          Measure.restrict_apply_le _ _
      _ < ⊤ := hS.measure_lt_top
  refine MemLp.of_bound (((continuous_wtQ ξ₀ a θ₀ b m₁ m₂ ix).measurable.comp
    measurable_lpinv).aestronglyMeasurable) M ?_
  filter_upwards [ae_restrict_mem hSm] with x hx
  obtain ⟨q, hq, rfl⟩ := hx
  rw [lpinv_lp (hQs hq)]
  exact hM q hq

/-- The weight as an element of L²(Ω; ℂ²). -/
def wtL (hθ₀ : -π < θ₀) (hθ₁ : θ₀ + b ≤ π) : Mass := (memLp_wtF ξ₀ a θ₀ b m₁ m₂ ix hθ₀ hθ₁).toLp _

/-- **The moment is an L² pairing**: ⟪W_ix, ι₀ u⟫ = m_ix(u) for a trial field u. -/
theorem inner_wtL (hθ₀ : -π < θ₀) (hθ₁ : θ₀ + b ≤ π) {κ : ℝ} (u : TestSol κ) :
    inner ℂ (wtL ξ₀ a θ₀ b m₁ m₂ ix hθ₀ hθ₁) (ι₀ₗ κ u) = LogPolar.momC ξ₀ a θ₀ b m₁ m₂ u.val ix := by
  have hS := isCompact_imQ ξ₀ a θ₀ b
  have hSm : MeasurableSet (LogPolar.lp '' cellQ ξ₀ a θ₀ b) := hS.isClosed.measurableSet
  have hQm : MeasurableSet (cellQ ξ₀ a θ₀ b) := measurableSet_Icc.prod measurableSet_Icc
  have hQs : cellQ ξ₀ a θ₀ b ⊆ LogPolar.strip := fun q hq =>
    ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  set h : Point → ℂ := fun x => ∑ i : Idx,
    ((exp (-(2 * (lpinv x).1)) * LogPolar.cellL ξ₀ a θ₀ b m₁ m₂ ix (lpinv x) i : ℝ) : ℂ) * u.val x i
    with hh
  rw [L2.inner_def]
  have e1 : ∫ x, inner ℂ ((wtL ξ₀ a θ₀ b m₁ m₂ ix hθ₀ hθ₁ : Mass) x) ((ι₀ₗ κ u : Mass) x) ∂dx =
      ∫ x, (LogPolar.lp '' cellQ ξ₀ a θ₀ b).indicator h x ∂dx := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_wtF ξ₀ a θ₀ b m₁ m₂ ix hθ₀ hθ₁), coeFn_ι₀ₗ κ u] with x hw hv
    rw [wtL, hw, hv, PiLp.inner_apply]
    unfold wtF
    by_cases hx : x ∈ LogPolar.lp '' cellQ ξ₀ a θ₀ b
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      simp only [wtQ, vec_apply, RCLike.inner_apply', hh, Complex.conj_ofReal]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp
  rw [e1]
  have e2 : ∫ x, (LogPolar.lp '' cellQ ξ₀ a θ₀ b).indicator h x ∂dx =
      ∫ x, (LogPolar.lp '' cellQ ξ₀ a θ₀ b).indicator h x := by
    rw [dx]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    by_cases hm : x ∈ LogPolar.lp '' cellQ ξ₀ a θ₀ b
    · rw [indicator_of_mem hm, hh]
      simp [u.lip.2.2.1 x hx]
    · exact indicator_of_notMem hm _
  rw [e2, integral_indicator hSm, LogPolar.integral_image_lp hQm hQs]
  unfold LogPolar.momC
  refine setIntegral_congr_fun hQm fun q hq => ?_
  have hE : ((exp (2 * q.1) : ℝ) : ℂ) * ((exp (-(2 * q.1)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  simp only [hh, lpinv_lp (hQs hq), Fin.sum_univ_two, Complex.real_smul, Complex.ofReal_mul]
  linear_combination ((LogPolar.cellL ξ₀ a θ₀ b m₁ m₂ ix q 0 : ℂ) * u.val (LogPolar.lp q) 0 +
    (LogPolar.cellL ξ₀ a θ₀ b m₁ m₂ ix q 1 : ℂ) * u.val (LogPolar.lp q) 1) * hE

end Weight


/-! ## 5. The cell table, Λ, and the lower bound of ∫ q on V_κ -/

/-- A cell table on a grid: knots `bx`, `bt` (scaled angles), boxes, kinds (`true` = kind ≥ 1) and certificates. -/
structure Table where
  nx : ℕ
  nt : ℕ
  nc : ℕ
  bx : ℕ → ℝ
  bt : ℕ → ℝ
  box : Fin nc → LogPolar.CellBox
  kind : Fin nc → Bool
  cert : Fin nc → LogPolar.CellCert

/-- **The cell premise** for the symbol `N`, budget `lim` and mass charge `Γ`: grid, cover (each element in exactly
one cell), kind-0 cells with `Ñ ≤ 0`, kind-≥1 cells with a valid certificate, `N ≤ 0` beyond the last knot. -/
structure Table.OK (T : Table) (N : Point → Matrix Idx Idx ℝ) (lim Γ : ℝ) : Prop where
  hbx : ∀ i < T.nx, T.bx i < T.bx (i + 1)
  hbt : ∀ j < T.nt, T.bt j < T.bt (j + 1)
  hbx0 : T.bx 0 = 0
  hbt0 : T.bt 0 = 0
  hbtn : T.bt T.nt = π
  hbox : ∀ c, (T.box c).i0 < (T.box c).i1 ∧ (T.box c).i1 ≤ T.nx ∧ (T.box c).j0 < (T.box c).j1 ∧
    (T.box c).j1 ≤ T.nt
  hcover : ∀ i < T.nx, ∀ j < T.nt, (Finset.univ.filter fun c => (T.box c).Mem i j).card = 1
  hfar : ∀ q ∈ Ici (T.bx T.nx) ×ˢ Icc 0 π, ∀ z : Idx → ℝ, LogPolar.rqf (N (LogPolar.lp q)) z ≤ 0
  h0 : ∀ c, T.kind c = false → ∀ q ∈ LogPolar.cellRect T.bx T.bt (T.box c), ∀ z : Idx → ℝ,
    LogPolar.rqf (LogPolar.Ntil N q) z ≤ 0
  h1 : ∀ c, T.kind c = true → (T.cert c).Valid N (LogPolar.boxXi T.bx (T.box c))
    (LogPolar.boxA T.bx (T.box c)) (LogPolar.boxTh T.bt (T.box c)) (LogPolar.boxB T.bt (T.box c)) lim Γ

/-- The angles of every cell lie in (−π, π]. -/
lemma Table.OK.angles {T : Table} {N : Point → Matrix Idx Idx ℝ} {lim Γ : ℝ} (h : T.OK N lim Γ) (c : Fin T.nc) :
    -π < LogPolar.boxTh T.bt (T.box c) ∧
      LogPolar.boxTh T.bt (T.box c) + LogPolar.boxB T.bt (T.box c) ≤ π := by
  obtain ⟨-, -, hj01, hj1⟩ := h.hbox c
  refine ⟨?_, ?_⟩
  · have : 0 ≤ LogPolar.boxTh T.bt (T.box c) :=
      h.hbt0 ▸ LogPolar.mono_of_succ T.bt h.hbt (Nat.zero_le _) (by omega)
    linarith [pi_pos]
  · simp only [LogPolar.boxTh, LogPolar.boxB, add_sub_cancel]
    exact h.hbtn ▸ LogPolar.mono_of_succ T.bt h.hbt hj1 le_rfl

/-- The index set of the rows: a cell and a column of its `Y`. -/
abbrev RowIdx (T : Table) : Type := Σ c : Fin T.nc, Fin (T.cert c).r

section Lam
variable (T : Table) (hθ : ∀ c, -π < LogPolar.boxTh T.bt (T.box c) ∧
  LogPolar.boxTh T.bt (T.box c) + LogPolar.boxB T.bt (T.box c) ≤ π)

/-- The weight of moment `ix` of cell `c`. -/
def cellW (c : Fin T.nc) (ix : Fin (LogPolar.cellDim (T.cert c).m₁ (T.cert c).m₂)) : Mass :=
  wtL (LogPolar.boxXi T.bx (T.box c)) (LogPolar.boxA T.bx (T.box c)) (LogPolar.boxTh T.bt (T.box c))
    (LogPolar.boxB T.bt (T.box c)) (T.cert c).m₁ (T.cert c).m₂ ix (hθ c).1 (hθ c).2

/-- The row functional `(c, j)`: `Σ_ix Y_ix,j ⟪W_c,ix, f⟫` on kind-≥1 cells, `0` on kind-0 cells. -/
def rowF (p : RowIdx T) : Mass →L[ℂ] ℂ :=
  if T.kind p.1 = true then
    ∑ ix, ((T.cert p.1).Y ix p.2 : ℂ) • innerSL ℂ (cellW T hθ p.1 ix)
  else 0

/-- Λ₀ on L²: the stacked rows. -/
def lamM : Mass →L[ℂ] EuclideanSpace ℂ (RowIdx T) :=
  (EuclideanSpace.equiv (RowIdx T) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => rowF T hθ p)

lemma norm_lamM_sq (f : Mass) : ‖lamM T hθ f‖ ^ 2 = ∑ p, ‖rowF T hθ p f‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

/-- On a trial field the stacked rows give the row sum of the cells. -/
lemma norm_lamM_trial {κ : ℝ} [Fact (0 < κ)] (u : TestSol κ) :
    ‖lamM T hθ (ι₀ κ u)‖ ^ 2 = rowsum T.bx T.bt T.box T.kind T.cert u.val := by
  rw [norm_lamM_sq, Fintype.sum_sigma, rowsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hk : T.kind c = true
  · rw [if_pos hk, LogPolar.obsSq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rowF, if_pos hk, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, ι₀_apply, cellW, inner_wtL]
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [rowF, if_neg hk]

/-- The number of rows. -/
abbrev nrow : ℕ := Fintype.card (RowIdx T)

variable (κ : ℝ) [Fact (0 < κ)]

/-- Λ₀ on V_κ, into `EuclideanSpace ℂ (Fin nrow)`. -/
def lam0 : Vκ κ →L[ℂ] EuclideanSpace ℂ (Fin (nrow T)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fintype.equivFin (RowIdx T))).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lamM T hθ).comp (ι κ))

/-- **Λ**: the rows of w and of its reflection. -/
def lam1 : Vκ κ →L[ℂ] EuclideanSpace ℂ (Fin (nrow T + nrow T)) :=
  (LinearMap.toContinuousLinearMap (Parity.appendL (nrow T) (nrow T))).comp
    ((lam0 T hθ κ).prod ((lam0 T hθ κ).comp (reflV κ).toContinuousLinearEquiv.toContinuousLinearMap))

lemma norm_lam0 (v : Vκ κ) : ‖lam0 T hθ κ v‖ = ‖lamM T hθ (ι κ v)‖ := by
  simp only [lam0, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]

lemma norm_lam1_trial (u : TestSol κ) :
    ‖lam1 T hθ κ (toVκ κ u)‖ ^ 2 = rowsum T.bx T.bt T.box T.kind T.cert u.val +
      rowsum T.bx T.bt T.box T.kind T.cert (reflY u.val) := by
  have h := Parity.norm_appendL_sq ((lam0 T hθ κ (toVκ κ u)), lam0 T hθ κ (reflV κ (toVκ κ u)))
  simp only [lam1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h ⊢
  rw [h, norm_lam0, norm_lam0, reflV_toVκ, ι_toVκ, ι_toVκ, norm_lamM_trial, norm_lamM_trial, reflT_val]

end Lam


/-! ## 6. The lower bound of ∫ q on V_κ, by density -/

lemma qf_symK_eq (cc η lm : ℝ) (k : ℕ) (x : Point) (z : Idx → ℂ) :
    LogPolar.qf (symK cc η lm k x) z =
      aK cc lm k * LogPolar.nsq z - q (centreField LC) LC (rotDelta k) η x (WithLp.toLp 2 z) := by
  rw [q_eq]
  simp only [LogPolar.qf, LogPolar.nsq, symK_apply, PiLp.inner_apply, mulVec_apply, RCLike.inner_apply',
    Fin.sum_univ_two, Fin.isValue, if_true]
  simp only [show ((0 : Idx) = 1) = False from by decide, show ((1 : Idx) = 0) = False from by decide,
    if_false]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.add_im, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma centreField_data : ∃ (_ : Measurable (centreField LC)) (B : ℝ) (_ : ∀ x k, |centreField LC x k| ≤ B)
    (Kb : ℝ≥0), LipschitzWith Kb (centreField LC) ∧
      (∀ᵐ x ∂dx, partialD 0 (centreField LC) x 0 + partialD 1 (centreField LC) x 1 = 0) ∧
      (∀ᵐ x ∂dx, ∀ k, centreField LC x k = e₁ k + baseFlow LC x k) := by
  obtain ⟨hm, ⟨B, hB⟩, ⟨Kb, hKb⟩, hdiv, hrep⟩ := centreField_props Base.radialKnotsData
    Base.angularKnotsData Base.wallKnotData Base.axisKnotData LC
  exact ⟨hm, B, hB, Kb, hKb, hdiv, hrep⟩

/-- **The cell premise bounds ∫ q from below on V_κ**:
`(A − Γ)‖ι w‖² − lim‖γ w‖² − ‖Λ w‖² ≤ ∫_Ω q(x, (ι w)(x)) dx`, A = cc·κ_k − δ_k ω_P + lm. -/
theorem cells_lower_V (κ : ℝ) [Fact (0 < κ)] (cc η lm : ℝ) (k : ℕ) (hη : 0 < η) (T : Table) {lim Γ : ℝ}
    (hlim : 0 ≤ lim) (hΓ : 0 ≤ Γ) (hT : T.OK (symK cc η lm k) lim Γ) (w : Vκ κ) :
    (aK cc lm k - Γ) * ‖ι κ w‖ ^ 2 - lim * ‖γ κ w‖ ^ 2 - ‖lam1 T hT.angles κ w‖ ^ 2 ≤
      ∫ x, q (centreField LC) LC (rotDelta k) η x ((ι κ w : Mass) x) ∂dx := by
  obtain ⟨hm, B, hB, Kb, hKb, -, -⟩ := centreField_data
  have hc : (0 : ℝ) ≤ LC := by norm_num [LC]
  have hδ : 0 ≤ rotDelta k := Freq.rotDelta_nonneg k
  rw [integral_q_eq (centreField LC) hm hKb hB hc hδ hη]
  set Q := qOp (centreField LC) hm hKb hB hc hδ hη
  have hcl : IsClosed {v : UniformSpace.Completion (TestSol κ) |
      (aK cc lm k - Γ) * ‖ι κ v‖ ^ 2 - lim * ‖γ κ v‖ ^ 2 - ‖lam1 T hT.angles κ v‖ ^ 2 ≤
        (inner ℂ (ι κ v) (Q (ι κ v))).re} := by
    refine isClosed_le ?_ ?_
    · exact ((continuous_const.mul (((ι κ).continuous.norm).pow 2)).sub
        (continuous_const.mul (((γ κ).continuous.norm).pow 2))).sub
        (((lam1 T hT.angles κ).continuous.norm).pow 2)
    · exact Complex.continuous_re.comp (((ι κ).continuous).inner (Q.continuous.comp (ι κ).continuous))
  refine UniformSpace.Completion.induction_on (p := fun v : UniformSpace.Completion (TestSol κ) =>
    (aK cc lm k - Γ) * ‖ι κ v‖ ^ 2 - lim * ‖γ κ v‖ ^ 2 - ‖lam1 T hT.angles κ v‖ ^ 2 ≤
      (inner ℂ (ι κ v) (Q (ι κ v))).re) w hcl fun u => ?_
  change (aK cc lm k - Γ) * ‖ι κ (toVκ κ u)‖ ^ 2 - lim * ‖γ κ (toVκ κ u)‖ ^ 2 -
    ‖lam1 T hT.angles κ (toVκ κ u)‖ ^ 2 ≤ (inner ℂ (ι κ (toVκ κ u)) (Q (ι κ (toVκ κ u)))).re
  rw [norm_lam1_trial, ι_toVκ, γ_toVκ, ← integral_q_eq (centreField LC) hm hKb hB hc hδ hη]
  have he : ∫ x, q (centreField LC) LC (rotDelta k) η x ((ι₀ κ u : Mass) x) ∂dx =
      ∫ x, (aK cc lm k * LogPolar.nsq (u.val x) - LogPolar.qf (symK cc η lm k x) (u.val x)) ∂dx := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ι₀ₗ κ u] with x hx
    rw [ι₀_apply, hx, qf_symK_eq]
    simp only [vec]
    ring
  obtain ⟨C, hC⟩ := symK_bound cc η lm k hη
  rw [he, integral_sub ((integrable_nsq u.lip).const_mul _) (integrable_qf u.lip (symK_meas cc η lm k) hC),
    integral_const_mul]
  have htr := trial_cells κ cc η lm k hη T.bx T.bt hT.hbx hT.hbt hT.hbx0 hT.hbt0 hT.hbtn T.box hT.hbox
    hT.hcover hT.hfar T.kind T.cert hlim hΓ hT.h0 hT.h1 u
  have hι : ‖ι₀ κ u‖ ^ 2 = ∫ x, LogPolar.nsq (u.val x) ∂dx := by rw [ι₀_apply, norm_ι₀ₗ_sq]; rfl
  rw [hι] at htr ⊢
  linarith

/-! ## 7. The rotated lower form of `centreK k` from the cells -/

lemma baseTransportK_eq (κ : ℝ) [Fact (0 < κ)] {hm : Measurable (centreField LC)} {B : ℝ}
    {hB : ∀ x k, |centreField LC x k| ≤ B} (hrep : ∀ᵐ x ∂dx, ∀ k, centreField LC x k = e₁ k + baseFlow LC x k) :
    Freq.baseTransportK κ LC = transOp κ (centreField LC) hm B hB := by
  unfold Freq.baseTransportK
  refine transOp_congr_ae _ _ _ _ _ ?_
  have h2 : ∀ᵐ x ∂dx, baseField LC x = baseFlow LC x := ae_restrict_of_ae (baseField_ae_eq LC)
  filter_upwards [hrep, h2] with x hx hx2
  funext k
  simp only [transportField, hx k, hx2]

/-- **The lower form of `centreK k` from the cell premise** (generic constants): for the program's c, η, gl, l_m,
with lim = 1 − η − c − gl ≥ 0 and the mass charge Γ = γ_k κ_k, there is a continuous linear Λ with
`(c − γ_k)‖w‖² + gl‖∇w‖² + (l_m + δ_k(8.5561k − ω_P))‖w‖₂² ≤ Re(d_k⟨w, centreK k w⟩) + ‖Λ w‖²` for every w. -/
theorem lower_of_cells (cc η gl lm : ℝ) (k : ℕ) (hη : 0 < η) (hlim : 0 ≤ 1 - η - cc - gl)
    (hγ : 0 ≤ rotGamma k) (T : Table)
    (hT : T.OK (symK cc η lm k) (1 - η - cc - gl) (rotGamma k * Freq.kapK k)) :
    ∃ (n : ℕ) (Λ : Freq.HSK k →L[ℂ] EuclideanSpace ℂ (Fin n)), ∀ w,
      (cc - rotGamma k) * ‖w‖ ^ 2 + gl * Freq.gK k w ^ 2 +
        (lm + rotDelta k * (8.5561 * k - omP k)) * Freq.mK k w ^ 2 ≤
        (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re + ‖Λ w‖ ^ 2 := by
  have hκ := Freq.kapK_pos k
  have hΓ : 0 ≤ rotGamma k * Freq.kapK k := mul_nonneg hγ hκ.le
  refine ⟨_, lam1 T hT.angles (Freq.kapK k), fun w => ?_⟩
  obtain ⟨hm, B, hB, Kb, hKb, hdiv, hrep⟩ := centreField_data
  have hc : (0 : ℝ) ≤ LC := by norm_num [LC]
  have hδ : 0 ≤ rotDelta k := Freq.rotDelta_nonneg k
  have hV := cells_lower_V (Freq.kapK k) cc η lm k hη T hlim hΓ hT w
  have hD := drift_strain_lower (centreField LC) (Freq.kapK k) hm B hB hKb hdiv hc hδ hη w
  rw [← baseTransportK_eq (Freq.kapK k) hrep] at hD
  have hG := grad_mass_rot (Freq.kapK k) (rotDelta k) (8.5561 * k) w
  have hsplit : (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re =
      ((1 - (rotDelta k : ℂ) * Complex.I) * (inner ℂ w (gradOp (Freq.kapK k) w) +
        (((8.5561 * k : ℝ) : ℂ) * Complex.I) * inner ℂ w (massOp (Freq.kapK k) w))).re +
      ((1 - (rotDelta k : ℂ) * Complex.I) * ((LC : ℂ) *
        inner ℂ w (Freq.baseTransportK (Freq.kapK k) LC w))).re := by
    rw [← Complex.add_re, ← mul_add]
    simp only [Freq.dRotK, Freq.centreK, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      inner_add_right, inner_smul_right]
  have hN := norm_sq_split (Freq.kapK k) w
  rw [hsplit, hG]
  simp only [Freq.gK, Freq.mK]
  rw [hN]
  have e1 : 0 ≤ rotGamma k * ‖γ (Freq.kapK k) w‖ ^ 2 := mul_nonneg hγ (sq_nonneg _)
  unfold aK at hV
  nlinarith [hV, hD, e1]


/-! ## 8. The instances: `lowCore` (k = 2…11) and `rotCore` (k = 12) -/

/-- The doubles of `cells.py:parameters(k)` for k = 2…11: c = .3, η = .35, gl = .010, l_m = .004. -/
def cLo : ℝ := (5404319552844595 / 18014398509481984 : ℚ)
def etaLo : ℝ := (3152519739159347 / 9007199254740992 : ℚ)
def glP : ℝ := (5764607523034235 / 576460752303423488 : ℚ)
def lmLo : ℝ := (1152921504606847 / 288230376151711744 : ℚ)
/-- k = 12: c = η = .45, gl = .010, l_m = .008. -/
def cHi : ℝ := (8106479329266893 / 18014398509481984 : ℚ)
def lmHi : ℝ := (1152921504606847 / 144115188075855872 : ℚ)

lemma rotGamma_nonneg (k : ℕ) : 0 ≤ rotGamma k := by
  unfold rotGamma; split <;> norm_num

/-- The mass reserve after the frequency mismatch: .0039 ≤ l_m + δ_k(8.5561k − fl(k·8.5561)), k = 2…11. -/
lemma lo_mass {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 11) :
    (0.0039 : ℝ) ≤ lmLo + rotDelta k * (8.5561 * k - omP k) := by
  unfold lmLo omP freqP
  interval_cases k <;> norm_num [rotDelta]

lemma hi_mass : (0.0079 : ℝ) ≤ lmHi + rotDelta 12 * (8.5561 * (12 : ℕ) - omP 12) := by
  unfold lmHi omP freqP
  norm_num [rotDelta]

/-- **The lower clause of `Freq.lowCore k` from the cells** (2 ≤ k ≤ 11): under the cell premise `Table.OK` for the
symbol `N_k = symK .3 .35 .004 k` with budget 1 − .35 − .3 − .010 and mass charge γ_k κ_k (program doubles), there is
a continuous linear Λ with the lower form of `lowCore` (reserves .0099, .0039) for every w ∈ HSK k. -/
theorem lowCore_lower_of_cells {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 11) (T : Table)
    (hT : T.OK (symK cLo etaLo lmLo k) (1 - etaLo - cLo - glP) (rotGamma k * Freq.kapK k)) :
    ∃ (n : ℕ) (Λ : Freq.HSK k →L[ℂ] EuclideanSpace ℂ (Fin n)), ∀ w,
      ((5404319552844595/18014398509481984:ℝ) - rotGamma k) * ‖w‖ ^ 2 + 0.0099 * Freq.gK k w ^ 2 +
        0.0039 * Freq.mK k w ^ 2 ≤ (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re + ‖Λ w‖ ^ 2 := by
  have hη : 0 < etaLo := by unfold etaLo; norm_num
  have hlim : 0 ≤ 1 - etaLo - cLo - glP := by unfold etaLo cLo glP; norm_num
  obtain ⟨n, Λ, h⟩ := lower_of_cells cLo etaLo glP lmLo k hη hlim (rotGamma_nonneg k) T hT
  refine ⟨n, Λ, fun w => ?_⟩
  have hw := h w
  have hc : cLo = (5404319552844595/18014398509481984:ℝ) := by unfold cLo; norm_num
  have hg : (0.0099 : ℝ) ≤ glP := by unfold glP; norm_num
  have hm := lo_mass hk2 hk
  rw [hc] at hw
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (Freq.gK k w)),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (Freq.mK k w))]

/-- **The lower clause of `Freq.rotCore` from the cells** (k = 12; c = η = .45, gl = .010, l_m = .008). -/
theorem rotCore_lower_of_cells (T : Table)
    (hT : T.OK (symK cHi cHi lmHi 12) (1 - cHi - cHi - glP) (rotGamma 12 * Freq.kapK 12)) :
    ∃ (n : ℕ) (Λ : Freq.HSK 12 →L[ℂ] EuclideanSpace ℂ (Fin n)), ∀ w,
      ((8106479329266893/18014398509481984:ℝ) - rotGamma 12) * ‖w‖ ^ 2 + 0.0099 * Freq.gK 12 w ^ 2 +
        0.0079 * Freq.mK 12 w ^ 2 ≤ (Freq.dRotK 12 * inner ℂ w (Freq.centreK 12 w)).re + ‖Λ w‖ ^ 2 := by
  have hη : 0 < cHi := by unfold cHi; norm_num
  have hlim : 0 ≤ 1 - cHi - cHi - glP := by unfold cHi glP; norm_num
  obtain ⟨n, Λ, h⟩ := lower_of_cells cHi cHi glP lmHi 12 hη hlim (rotGamma_nonneg 12) T hT
  refine ⟨n, Λ, fun w => ?_⟩
  have hw := h w
  have hc : cHi = (8106479329266893/18014398509481984:ℝ) := by unfold cHi; norm_num
  have hg : (0.0099 : ℝ) ≤ glP := by unfold glP; norm_num
  have hm := hi_mass
  rw [hc] at hw
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (Freq.gK 12 w)),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (Freq.mK 12 w))]

/-- The far premise in the radius form of the spec (`N ≤ 0` for |x| ≥ R) gives `Table.OK.hfar` when the mesh ends
beyond R. -/
lemma far_of_radius {N : Point → Matrix Idx Idx ℝ} {R X : ℝ} (hR : R ≤ exp X)
    (hfar : ∀ x, R ≤ radius x → ∀ z : Idx → ℝ, LogPolar.rqf (N x) z ≤ 0) :
    ∀ q ∈ Ici X ×ˢ Icc 0 π, ∀ z : Idx → ℝ, LogPolar.rqf (N (LogPolar.lp q)) z ≤ 0 := by
  rintro q ⟨hq, -⟩ z
  refine hfar _ ?_ z
  rw [radius_lp]
  exact hR.trans (exp_le_exp.2 hq)

/-- e^{9.8387} ≥ 17000 (both meshes end at bx = 9.838795564470646, r ≈ 18747). -/
lemma exp_mesh_end : (17000 : ℝ) ≤ exp 9.8387 := by
  have h9 : (2.7182818283 : ℝ) ^ 9 ≤ exp 9 := by
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 9
  have h8 : (1 + 0.8387 + 0.8387 ^ 2 / 2 : ℝ) ≤ exp 0.8387 := Real.quadratic_le_exp_of_nonneg (by norm_num)
  have e : exp 9.8387 = exp 9 * exp 0.8387 := by rw [← exp_add]; norm_num
  rw [e]
  have h9p : (0 : ℝ) ≤ 2.7182818283 ^ 9 := by positivity
  calc (17000 : ℝ) ≤ 2.7182818283 ^ 9 * (1 + 0.8387 + 0.8387 ^ 2 / 2) := by norm_num
    _ ≤ exp 9 * exp 0.8387 := mul_le_mul h9 h8 (by norm_num) (exp_pos _).le

end LowCells
end Karman.Wake

#print axioms Karman.Wake.LowCells.symK_bound
#print axioms Karman.Wake.LowCells.symK_refl
#print axioms Karman.Wake.LowCells.upper_eq
#print axioms Karman.Wake.LowCells.split_refl
#print axioms Karman.Wake.LowCells.trial_cells
#print axioms Karman.Wake.LowCells.inner_wtL
#print axioms Karman.Wake.LowCells.cells_lower_V
#print axioms Karman.Wake.LowCells.lower_of_cells
#print axioms Karman.Wake.LowCells.lowCore_lower_of_cells
#print axioms Karman.Wake.LowCells.rotCore_lower_of_cells
#print axioms Karman.Wake.LowCells.exp_mesh_end
