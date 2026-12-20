import Karman.VKappa
import Karman.FormExtend
import Karman.RotationData
import Karman.StreamPencil
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # The mass map of V_κ into L²(Ω)²

`Mass` is the complex Hilbert space L²(Ω; ℂ²) for `dx = volume.restrict Ω`, with
⟪f, g⟫ = ∫_Ω Σ_k conj(f_k) g_k. The inclusion of the trial fields, `ι₀ κ u = [u]`, is bounded by
‖[u]‖ ≤ ‖u‖_{V_κ} / √κ (`l2_le`); `ι κ` is its extension to `V_κ`, and the mass operator is
`massOp κ = (ι κ)† ∘ ι κ`, so that ⟪y, massOp x⟫ = ⟪ι y, ι x⟫. The mass clause of `bandData` in
`Karman/Main.lean` is discharged for κ = `rotKappa 1` (`massScale = √(rotKappa 1)`) and any
pencil with `M = T0 • massOp` (`mass_clause`, `mass_clause_pencil`).

Designs compared:
* (rejected) the Riesz operator of the L² form `(u, v) ↦ ∫ Σ conj(u_k) v_k` through
  `Karman.Forms.formOp`: gives the operator but not the map `ι` into a Hilbert space that the
  clause asks for, so ι would still have to be built and identified with it.
* (adopted) `ι` first (`MemLp.toLp`, extended by `ContinuousLinearMap.extend` along the dense
  embedding), then `massOp = ι† ∘L ι`: the clause's identity is `adjoint_inner_right`, one line.

Control: `ι κ` is not the zero map (`ι_curlElem_ne_zero`), so the bound is not vacuous. -/

noncomputable section
namespace Karman.Wake
namespace VK
open MeasureTheory UniformSpace
open scoped ComplexConjugate

/-- Complex L²(Ω)², with `⟪f, g⟫ = ∫ Σ_k conj (f_k) g_k ∂dx`. -/
abbrev Mass : Type := Lp (EuclideanSpace ℂ Idx) 2 dx

/-- A field as a function into `EuclideanSpace ℂ Idx`. -/
def vec (f : Field ℂ) (x : Point) : EuclideanSpace ℂ Idx := WithLp.toLp 2 (f x)

@[simp] lemma vec_apply (f : Field ℂ) (x : Point) (k : Idx) : vec f x k = f x k := rfl

lemma memLp_vec {f : Field ℂ} (hf : LipSol f) : MemLp (vec f) 2 dx := by
  have hc : Continuous (vec f) :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Idx => ℂ)).comp hf.continuous
  have hs : HasCompactSupport (vec f) :=
    hf.2.1.comp_left (g := WithLp.toLp 2) (WithLp.toLp_zero 2)
  exact (hc.memLp_of_hasCompactSupport (μ := volume) hs).restrict Ω

lemma vec_add {κ : ℝ} (u v : TestSol κ) : vec (u + v).val = vec u.val + vec v.val := by
  funext x; simp [vec]

lemma vec_smul {κ : ℝ} (c : ℂ) (u : TestSol κ) : vec (c • u).val = c • vec u.val := by
  funext x; simp [vec]

variable (κ : ℝ)

/-- The inclusion of the trial fields in `Mass`, as a linear map. -/
def ι₀ₗ : TestSol κ →ₗ[ℂ] Mass where
  toFun u := (memLp_vec u.lip).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => by rw [vec_add])
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => by rw [vec_smul])

lemma coeFn_ι₀ₗ (u : TestSol κ) : (ι₀ₗ κ u : Point → EuclideanSpace ℂ Idx) =ᵐ[dx] vec u.val :=
  MemLp.coeFn_toLp (memLp_vec u.lip)

/-- The L² pairing of two trial fields. -/
theorem inner_ι₀ₗ (u v : TestSol κ) :
    inner ℂ (ι₀ₗ κ v) (ι₀ₗ κ u) = ∫ x, ∑ k : Idx, conj (v.val x k) * u.val x k ∂dx := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ι₀ₗ κ v, coeFn_ι₀ₗ κ u] with x hv hu
  rw [hv, hu, PiLp.inner_apply]
  simp only [vec_apply, RCLike.inner_apply']

theorem norm_ι₀ₗ_sq (u : TestSol κ) :
    ‖ι₀ₗ κ u‖ ^ 2 = ∫ x, ∑ k : Idx, ‖u.val x k‖ ^ 2 ∂dx := by
  have h := inner_ι₀ₗ κ u u
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : (∫ x, ∑ k : Idx, conj (u.val x k) * u.val x k ∂dx) =
      ((∫ x, ∑ k : Idx, ‖u.val x k‖ ^ 2 ∂dx : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  rw [h2] at h
  have h4 : ((‖ι₀ₗ κ u‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ∑ k : Idx, ‖u.val x k‖ ^ 2 ∂dx : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact h
  exact Complex.ofReal_injective h4

/-- Control: the inclusion is injective on trial fields (`ι₀ₗ κ u = 0` forces `u = 0`). -/
theorem ι₀ₗ_eq_zero {u : TestSol κ} (h : ι₀ₗ κ u = 0) : u = 0 := by
  have h1 : (ι₀ₗ κ u : Point → EuclideanSpace ℂ Idx) =ᵐ[dx] 0 := Lp.eq_zero_iff_ae_eq_zero.1 h
  have h2 : ∀ᵐ x ∂dx, vec u.val x = 0 := (coeFn_ι₀ₗ κ u).symm.trans h1
  have hΩ : ∀ᵐ x ∂volume, x ∈ Ω → u.val x = 0 := by
    rw [dx, ae_restrict_iff' isOpen_Ω.measurableSet] at h2
    filter_upwards [h2] with x hx hxΩ
    exact (WithLp.toLp_eq_zero 2).1 (hx hxΩ)
  have hall : u.val =ᵐ[volume] 0 := by
    filter_upwards [hΩ] with x hx
    by_cases hxΩ : x ∈ Ω
    · exact hx hxΩ
    · exact u.lip.2.2.1 x hxΩ
  exact TestSol.ext ((u.lip.continuous.ae_eq_iff_eq volume continuous_const).1 hall)

variable [Fact (0 < κ)]

theorem norm_ι₀ₗ_le (u : TestSol κ) : ‖ι₀ₗ κ u‖ ≤ ‖u‖ / Real.sqrt κ := by
  have h := l2_le κ u
  rw [← norm_ι₀ₗ_sq, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-- `ι₀ κ : TestSol κ →L[ℂ] Mass`, u ↦ [u], with ‖ι₀ u‖ ≤ ‖u‖ / √κ. -/
def ι₀ : TestSol κ →L[ℂ] Mass :=
  (ι₀ₗ κ).mkContinuous (Real.sqrt κ)⁻¹ fun u => by
    rw [mul_comm, ← div_eq_mul_inv]
    exact norm_ι₀ₗ_le κ u

lemma ι₀_apply (u : TestSol κ) : ι₀ κ u = ι₀ₗ κ u := rfl

theorem norm_ι₀_le (u : TestSol κ) : ‖ι₀ κ u‖ ≤ ‖u‖ / Real.sqrt κ := norm_ι₀ₗ_le κ u

/-- `ι κ : V_κ →L[ℂ] Mass`, the extension of `ι₀ κ` to the completion. -/
def ι : Vκ κ →L[ℂ] Mass :=
  ContinuousLinearMap.extend (ι₀ κ) (Completion.toComplL : TestSol κ →L[ℂ] Completion (TestSol κ))

theorem ι_toVκ (u : TestSol κ) : ι κ (toVκ κ u) = ι₀ κ u := by
  have h := ContinuousLinearMap.extend_eq (ι₀ κ) Forms.dense_coe Forms.inducing_coe u
  simp only [Completion.coe_toComplL] at h
  exact h

theorem norm_ι_le (x : Vκ κ) : ‖ι κ x‖ ≤ ‖x‖ / Real.sqrt κ := by
  have hcl : IsClosed {x : Completion (TestSol κ) | ‖ι κ x‖ ≤ ‖(x : Vκ κ)‖ / Real.sqrt κ} :=
    isClosed_le (ι κ).continuous.norm (continuous_norm.div_const _)
  refine Completion.induction_on (p := fun x : Completion (TestSol κ) =>
    ‖ι κ x‖ ≤ ‖(x : Vκ κ)‖ / Real.sqrt κ) x hcl fun u => ?_
  change ‖ι κ (toVκ κ u)‖ ≤ ‖toVκ κ u‖ / Real.sqrt κ
  rw [ι_toVκ, norm_toVκ]
  exact norm_ι₀_le κ u

/-- The mass operator `massOp κ = (ι κ)† ∘L ι κ` on V_κ. -/
def massOp : Vκ κ →L[ℂ] Vκ κ := ContinuousLinearMap.adjoint (ι κ) ∘L ι κ

theorem inner_massOp (x y : Vκ κ) : inner ℂ y (massOp κ x) = inner ℂ (ι κ y) (ι κ x) := by
  rw [massOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- On trial fields the mass form is the L² pairing `∫ Σ_k conj(v_k) u_k ∂dx`. -/
theorem inner_massOp_toVκ (u v : TestSol κ) :
    inner ℂ (toVκ κ v) (massOp κ (toVκ κ u)) =
      ∫ x, ∑ k : Idx, conj (v.val x k) * u.val x k ∂dx := by
  rw [inner_massOp, ι_toVκ, ι_toVκ, ι₀_apply, ι₀_apply]
  exact inner_ι₀ₗ κ u v

/-- Control: `ι κ` is not the zero map (it is nonzero on the rotated gradient of the bump). -/
theorem ι_curlElem_ne_zero : ι κ (toVκ κ (curlElem κ)) ≠ 0 := by
  rw [ι_toVκ, ι₀_apply]
  intro h
  have h3 := congrArg TestSol.val (ι₀ₗ_eq_zero κ h)
  simp only [curlElem, TestSol.val_mk, TestSol.val_zero] at h3
  exact curlField_ne_zero h3

/-! ## The mass clause of `bandData` at κ = `rotKappa 1` -/

instance fact_rotKappa_one : Fact (0 < rotKappa 1) := ⟨by norm_num [rotKappa]⟩

theorem mass_clause :
    (∀ x : Vκ (rotKappa 1), ‖ι (rotKappa 1) x‖ ≤ ‖x‖ / massScale) ∧
    ∀ x y : Vκ (rotKappa 1), inner ℂ y (((T0 : ℂ) • massOp (rotKappa 1)) x) =
      (T0 : ℂ) * inner ℂ (ι (rotKappa 1) y) (ι (rotKappa 1) x) := by
  refine ⟨fun x => norm_ι_le (rotKappa 1) x, fun x y => ?_⟩
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, inner_massOp]

/-- The clause exactly as it stands in `bandData`, for any pencil with `M = T0 • massOp`. -/
theorem mass_clause_pencil (A : StreamPencil (Vκ (rotKappa 1)))
    (hA : A.M = (T0 : ℂ) • massOp (rotKappa 1)) :
    ∃ ι' : Vκ (rotKappa 1) →ₗ[ℂ] Mass, (∀ x, ‖ι' x‖ ≤ ‖x‖ / massScale) ∧
      (∀ x y, inner ℂ y (A.M x) = (T0 : ℂ) * inner ℂ (ι' y) (ι' x)) := by
  refine ⟨(ι (rotKappa 1)).toLinearMap, mass_clause.1, fun x y => ?_⟩
  rw [hA]
  exact mass_clause.2 x y

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.ι₀
#print axioms Karman.Wake.VK.ι_toVκ
#print axioms Karman.Wake.VK.norm_ι_le
#print axioms Karman.Wake.VK.inner_massOp
#print axioms Karman.Wake.VK.inner_massOp_toVκ
#print axioms Karman.Wake.VK.ι_curlElem_ne_zero
#print axioms Karman.Wake.VK.mass_clause
#print axioms Karman.Wake.VK.mass_clause_pencil
