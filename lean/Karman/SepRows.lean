import Karman.LowCells
import Karman.FeatureMap

/-! # The row representer of the separation cells in the feature space

`lam1 T hθ κ : V_κ →L[ℂ] ℂ^{nrow + nrow}` (`Karman/LowCells.lean`, §5) is the stack of the rows of `w` and of
its reflection `reflV κ w`. It factors through the mass map: `lam1 = lamL ∘ ι κ` (`lam1_eq`), where
`lamL : Mass →L[ℂ] ℂ^{nrow + nrow}` does not depend on κ; the reflection on `V_κ` is carried to the L²
reflection `reflM f = (x ↦ (f₀(x₁, −x₂), −f₁(x₁, −x₂)))` of `Mass` (`ι_reflV`). Since
`em κ w = (curl w, √κ ι w)`, the functional `w ↦ ⟪x, lam1 w⟫` is represented in the feature space by
`rowRep x = (0, (√κ)⁻¹ lamL† x)` (`inner_rowRep`), with `‖rowRep x‖² = κ⁻¹ ‖lamL† x‖²` (`norm_rowRep_sq`), and
`lamL† x` is written out as a finite combination of the cell weights (`adjoint_lamL_apply`).

Control: `controls/SepRowsFail.lean` (√κ in place of its inverse, κ in place of κ⁻¹). -/

noncomputable section
namespace Karman.Wake
namespace LowCells
open MeasureTheory Set Filter UniformSpace
open scoped ComplexConjugate
open VK

/-! ## 1. The reflection of `Mass` -/

/-- The sign change `v ↦ (v₀, −v₁)` of ℂ², as a ℂ-linear map. -/
def ySgnₗ : EuclideanSpace ℂ Idx →ₗ[ℂ] EuclideanSpace ℂ Idx where
  toFun v := WithLp.toLp 2 (fun k => ySgn k * v k)
  map_add' v w := by ext k; simp [mul_add]
  map_smul' c v := by ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma ySgnₗ_apply (v : EuclideanSpace ℂ Idx) (k : Idx) : ySgnₗ v k = ySgn k * v k := rfl

lemma ySgnₗ_invol : Function.Involutive ySgnₗ := fun v => by
  ext k; rw [ySgnₗ_apply, ySgnₗ_apply, ← mul_assoc, ySgn_mul_self, one_mul]

lemma norm_ySgn (k : Idx) : ‖ySgn k‖ = 1 := by
  revert k; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp

lemma norm_ySgnₗ (v : EuclideanSpace ℂ Idx) : ‖ySgnₗ v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ySgnₗ_apply, norm_mul, norm_ySgn, one_mul]

/-- The sign change as a linear isometry equivalence of ℂ². -/
def ySgnI : EuclideanSpace ℂ Idx ≃ₗᵢ[ℂ] EuclideanSpace ℂ Idx :=
  { LinearEquiv.ofInvolutive ySgnₗ ySgnₗ_invol with norm_map' := norm_ySgnₗ }

/-- The reflection of `Mass`, as a continuous linear map: compose with `rYL`, then change the sign of the
second component. -/
def reflM₀ : Mass →L[ℂ] Mass :=
  (ySgnI.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 dx).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (⇑rYL) mp_rYL_dx).toContinuousLinearMap

lemma coeFn_reflM₀ (f : Mass) :
    (reflM₀ f : Point → EuclideanSpace ℂ Idx) =ᵐ[dx] fun x => ySgnI (f (rYL x)) := by
  have h1 := ySgnI.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := dx)
    (Lp.compMeasurePreservingₗᵢ ℂ (⇑rYL) mp_rYL_dx f)
  have h2 := Lp.coeFn_compMeasurePreserving f mp_rYL_dx
  filter_upwards [h1, h2] with x hx1 hx2
  change (ySgnI.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 dx
    (Lp.compMeasurePreservingₗᵢ ℂ (⇑rYL) mp_rYL_dx f)) x = _
  rw [hx1]
  change ySgnI ((Lp.compMeasurePreserving (⇑rYL) mp_rYL_dx f) x) = _
  rw [hx2]
  rfl

lemma norm_reflM₀ (f : Mass) : ‖reflM₀ f‖ = ‖f‖ := by
  have h : ‖reflM₀ f‖ = ‖Lp.compMeasurePreserving (E := EuclideanSpace ℂ Idx) (p := 2) (⇑rYL)
      mp_rYL_dx f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [coeFn_reflM₀ f, Lp.coeFn_compMeasurePreserving f mp_rYL_dx] with x h1 h2
    rw [h1, h2]
    exact ySgnI.norm_map _
  rw [h, Lp.norm_compMeasurePreserving]

lemma reflM₀_invol : Function.Involutive reflM₀ := fun f => by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflM₀ (reflM₀ f),
    ae_comp_rYL (p := fun x => reflM₀ f x = ySgnI (f (rYL x))) (coeFn_reflM₀ f)] with x h1 h2
  rw [h1, h2, rYL_rYL]
  exact ySgnₗ_invol _

/-- **The reflection of `Mass`**: `(reflM f)(x) = (f₀(x₁, −x₂), −f₁(x₁, −x₂))`, a linear isometry
equivalence. -/
def reflM : Mass ≃ₗᵢ[ℂ] Mass :=
  { LinearEquiv.ofInvolutive reflM₀.toLinearMap reflM₀_invol with norm_map' := norm_reflM₀ }

lemma reflM_apply (f : Mass) : reflM f = reflM₀ f := rfl

/-- The a.e. formula of `reflM`. -/
theorem coeFn_reflM (f : Mass) :
    (reflM f : Point → EuclideanSpace ℂ Idx) =ᵐ[dx]
      fun x => WithLp.toLp 2 (fun k => ySgn k * f (rYL x) k) := by
  filter_upwards [coeFn_reflM₀ f] with x hx
  rw [reflM_apply, hx]
  rfl

theorem reflM_reflM (f : Mass) : reflM (reflM f) = f := reflM₀_invol f

theorem inner_reflM_left (f g : Mass) : inner ℂ (reflM f) g = inner ℂ f (reflM g) :=
  Parity.inner_J_left reflM_reflM f g

/-- **The mass map intertwines the reflections**: `ι (reflV w) = reflM (ι w)`. -/
theorem ι_reflV (κ : ℝ) [Fact (0 < κ)] (w : Vκ κ) : ι κ (reflV κ w) = reflM (ι κ w) := by
  induction w using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((ι κ).continuous.comp (reflV κ).continuous)
      (reflM.continuous.comp (ι κ).continuous)
  | ih u =>
    change ι κ (reflV κ (toVκ κ u)) = reflM (ι κ (toVκ κ u))
    rw [reflV_toVκ, ι_toVκ, ι_toVκ, ι₀_apply, ι₀_apply]
    refine Lp.ext ?_
    filter_upwards [coeFn_ι₀ₗ κ (reflT κ u), coeFn_reflM (ι₀ₗ κ u),
      ae_comp_rYL (p := fun x => ι₀ₗ κ u x = vec u.val x) (coeFn_ι₀ₗ κ u)] with x h1 h2 h3
    rw [h1, h2, h3]
    ext k
    simp only [vec_apply, reflT_val, reflY_apply]

/-! ## 2. Λ on `Mass` -/

section Rows
variable (T : Table) (hθ : ∀ c, -Real.pi < LogPolar.boxTh T.bt (T.box c) ∧
  LogPolar.boxTh T.bt (T.box c) + LogPolar.boxB T.bt (T.box c) ≤ Real.pi)

/-- The reindexing `ℂ^{RowIdx T} ≅ ℂ^{nrow T}` used by `lam0`. -/
def rowP : EuclideanSpace ℂ (RowIdx T) →L[ℂ] EuclideanSpace ℂ (Fin (nrow T)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fintype.equivFin (RowIdx T))).toContinuousLinearEquiv.toContinuousLinearMap

/-- **Λ on `Mass`**: `f ↦ (rows of f, rows of reflM f)`; independent of κ. -/
def lamL : Mass →L[ℂ] EuclideanSpace ℂ (Fin (nrow T + nrow T)) :=
  (LinearMap.toContinuousLinearMap (Parity.appendL (nrow T) (nrow T))).comp
    (((rowP T).comp (lamM T hθ)).prod
      (((rowP T).comp (lamM T hθ)).comp reflM.toContinuousLinearEquiv.toContinuousLinearMap))

/-- **Λ factors through the mass map**: `lam1 = lamL ∘ ι κ`. -/
theorem lam1_eq (κ : ℝ) [Fact (0 < κ)] : lam1 T hθ κ = lamL T hθ ∘L ι κ := by
  refine ContinuousLinearMap.ext fun w => ?_
  change Parity.appendL _ _ (lam0 T hθ κ w, lam0 T hθ κ (reflV κ w)) =
    Parity.appendL _ _ (rowP T (lamM T hθ (ι κ w)), rowP T (lamM T hθ (reflM (ι κ w))))
  rw [← ι_reflV]
  rfl

/-- The Riesz vector of the row `p`: `Σ_ix Y_ix,j W_c,ix` on kind-≥1 cells, `0` on kind-0 cells. -/
def rowW (p : RowIdx T) : Mass :=
  if T.kind p.1 = true then ∑ ix, ((T.cert p.1).Y ix p.2 : ℂ) • cellW T hθ p.1 ix else 0

lemma rowF_eq_inner (p : RowIdx T) (f : Mass) : rowF T hθ p f = inner ℂ (rowW T hθ p) f := by
  by_cases hk : T.kind p.1 = true
  · simp only [rowF, rowW, if_pos hk, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, sum_inner, inner_smul_left,
      Complex.conj_ofReal]
  · simp only [rowF, rowW, if_neg hk, ContinuousLinearMap.zero_apply, inner_zero_left]

lemma lamL_left (f : Mass) (p : RowIdx T) :
    lamL T hθ f (Fin.castAdd (nrow T) (Fintype.equivFin (RowIdx T) p)) = rowF T hθ p f := by
  change Fin.append (fun i => rowP T (lamM T hθ f) i) (fun j => rowP T (lamM T hθ (reflM f)) j)
    (Fin.castAdd (nrow T) (Fintype.equivFin (RowIdx T) p)) = _
  rw [Fin.append_left]
  change lamM T hθ f ((Fintype.equivFin (RowIdx T)).symm (Fintype.equivFin (RowIdx T) p)) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma lamL_right (f : Mass) (p : RowIdx T) :
    lamL T hθ f (Fin.natAdd (nrow T) (Fintype.equivFin (RowIdx T) p)) = rowF T hθ p (reflM f) := by
  change Fin.append (fun i => rowP T (lamM T hθ f) i) (fun j => rowP T (lamM T hθ (reflM f)) j)
    (Fin.natAdd (nrow T) (Fintype.equivFin (RowIdx T) p)) = _
  rw [Fin.append_right]
  change lamM T hθ (reflM f) ((Fintype.equivFin (RowIdx T)).symm (Fintype.equivFin (RowIdx T) p)) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma inner_lamL (x : EuclideanSpace ℂ (Fin (nrow T + nrow T))) (f : Mass) :
    inner ℂ x (lamL T hθ f) =
      ∑ p : RowIdx T, conj (x (Fin.castAdd (nrow T) (Fintype.equivFin (RowIdx T) p))) *
          inner ℂ (rowW T hθ p) f +
        ∑ p : RowIdx T, conj (x (Fin.natAdd (nrow T) (Fintype.equivFin (RowIdx T) p))) *
          inner ℂ (rowW T hθ p) (reflM f) := by
  rw [PiLp.inner_apply, Fin.sum_univ_add, ← (Fintype.equivFin (RowIdx T)).sum_comp,
    ← (Fintype.equivFin (RowIdx T)).sum_comp]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [RCLike.inner_apply', lamL_left, rowF_eq_inner]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [RCLike.inner_apply', lamL_right, rowF_eq_inner]

/-- **The adjoint of Λ on `Mass`**, written out: the first half of `x` weights the row vectors, the second
half weights them and is reflected. (`Y` is real, so no conjugate appears on it.) -/
theorem adjoint_lamL_apply (x : EuclideanSpace ℂ (Fin (nrow T + nrow T))) :
    ContinuousLinearMap.adjoint (lamL T hθ) x =
      ∑ p : RowIdx T, x (Fin.castAdd (nrow T) (Fintype.equivFin (RowIdx T) p)) •
          (if T.kind p.1 = true then ∑ ix, ((T.cert p.1).Y ix p.2 : ℂ) • cellW T hθ p.1 ix else 0) +
        reflM (∑ p : RowIdx T, x (Fin.natAdd (nrow T) (Fintype.equivFin (RowIdx T) p)) •
          (if T.kind p.1 = true then ∑ ix, ((T.cert p.1).Y ix p.2 : ℂ) • cellW T hθ p.1 ix else 0)) := by
  change _ = ∑ p : RowIdx T, x (Fin.castAdd (nrow T) (Fintype.equivFin (RowIdx T) p)) • rowW T hθ p +
    reflM (∑ p : RowIdx T, x (Fin.natAdd (nrow T) (Fintype.equivFin (RowIdx T) p)) • rowW T hθ p)
  refine ext_inner_right ℂ fun f => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_lamL, inner_add_left, inner_reflM_left, sum_inner,
    sum_inner]
  simp only [inner_smul_left]

/-! ## 3. The representer in the feature space -/

variable (κ : ℝ) [Fact (0 < κ)]

/-- **The row representer**: `rowRep x = (0, (√κ)⁻¹ lamL† x)` in `Feature`. -/
def rowRep (x : EuclideanSpace ℂ (Fin (nrow T + nrow T))) : VK.Feature :=
  WithLp.toLp 2 (0, (((Real.sqrt κ)⁻¹ : ℝ) : ℂ) • (ContinuousLinearMap.adjoint (lamL T hθ)) x)

/-- **`rowRep x` represents `w ↦ ⟪x, Λ w⟫`**: `⟪x, lam1 w⟫ = ⟪rowRep x, em w⟫`. -/
theorem inner_rowRep (x : EuclideanSpace ℂ (Fin (nrow T + nrow T))) (w : Vκ κ) :
    inner ℂ x (lam1 T hθ κ w) = inner ℂ (rowRep T hθ κ x) (em κ w) := by
  have hs : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 Fact.out).ne'
  rw [em_apply, rowRep, WithLp.prod_inner_apply]
  simp only [inner_zero_left, zero_add, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs, Complex.ofReal_one, one_mul,
    ContinuousLinearMap.adjoint_inner_left, lam1_eq, ContinuousLinearMap.comp_apply]

/-- **The norm of the representer**: `‖rowRep x‖² = κ⁻¹ ‖lamL† x‖²`. -/
theorem norm_rowRep_sq (x : EuclideanSpace ℂ (Fin (nrow T + nrow T))) :
    ‖rowRep T hθ κ x‖ ^ 2 = κ⁻¹ * ‖(ContinuousLinearMap.adjoint (lamL T hθ)) x‖ ^ 2 := by
  have hκ : (0 : ℝ) ≤ κ := (Fact.out : 0 < κ).le
  rw [rowRep, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg κ)),
    mul_pow, inv_pow, Real.sq_sqrt hκ]
  ring

end Rows

end LowCells
end Karman.Wake

#print axioms Karman.Wake.LowCells.ι_reflV
#print axioms Karman.Wake.LowCells.lam1_eq
#print axioms Karman.Wake.LowCells.inner_rowRep
#print axioms Karman.Wake.LowCells.norm_rowRep_sq
#print axioms Karman.Wake.LowCells.adjoint_lamL_apply
#print axioms Karman.Wake.LowCells.coeFn_reflM
