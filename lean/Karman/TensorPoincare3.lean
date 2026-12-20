import Karman.TensorPoincare2

/-! # Tensor Poincaré, part 3: rectangles, Fubini, fibre derivatives, tensor polynomials

* `fubini_yx`, `fubini_xy`, `intble_yx`, `intble_xy`: an integrable function on the rectangle
  `Icc x₀ (x₀+a) ×ˢ Icc y₀ (y₀+b)` integrates as iterated interval integrals in either order, and its
  partial integrals are interval integrable;
* `deriv_fibre_x`, `deriv_fibre_y`: where `v` is differentiable, the derivative of a fibre is the
  repository's partial derivative `fderiv ℝ v z (1, 0)` (resp. `(0, 1)`);
* `ae_fibre_deriv_x`, `ae_fibre_deriv_y`: for a globally Lipschitz `v` (Rademacher), for a.e. fibre the
  fibre integrals of the two agree;
* `IsTensorPoly m₁ m₂ P`: `P (x, y) = Σ_{i ≤ m₁, j ≤ m₂} c i j xⁱ yʲ`, with closure lemmas.
Spec: `../notes/lean/tensor-poincare-spec.md`.
-/

noncomputable section
namespace Karman.Wake.Poinc
open Polynomial MeasureTheory Set
open scoped ComplexConjugate

/-- The closed rectangle `[x₀, x₀ + a] × [y₀, y₀ + b]`. -/
abbrev rect (x₀ a y₀ b : ℝ) : Set (ℝ × ℝ) := Icc x₀ (x₀ + a) ×ˢ Icc y₀ (y₀ + b)

section fubini
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma setIntegral_Icc_eq (g : ℝ → E) {x₀ a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Icc x₀ (x₀ + a), g x = ∫ x in x₀..x₀ + a, g x := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

lemma restrict_rect (x₀ a y₀ b : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (rect x₀ a y₀ b)
      = (volume.restrict (Icc x₀ (x₀ + a))).prod (volume.restrict (Icc y₀ (y₀ + b))) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

variable [CompleteSpace E] {x₀ a y₀ b : ℝ}

lemma fubini_yx (ha : 0 ≤ a) (hb : 0 ≤ b) {f : ℝ × ℝ → E} (hf : IntegrableOn f (rect x₀ a y₀ b)) :
    ∫ z in rect x₀ a y₀ b, f z = ∫ y in y₀..y₀ + b, ∫ x in x₀..x₀ + a, f (x, y) := by
  rw [IntegrableOn, restrict_rect] at hf
  rw [restrict_rect, integral_prod_symm f hf, setIntegral_Icc_eq _ hb]
  congr 1; ext y; exact setIntegral_Icc_eq _ ha

lemma fubini_xy (ha : 0 ≤ a) (hb : 0 ≤ b) {f : ℝ × ℝ → E} (hf : IntegrableOn f (rect x₀ a y₀ b)) :
    ∫ z in rect x₀ a y₀ b, f z = ∫ x in x₀..x₀ + a, ∫ y in y₀..y₀ + b, f (x, y) := by
  rw [IntegrableOn, restrict_rect] at hf
  rw [restrict_rect, integral_prod f hf, setIntegral_Icc_eq _ ha]
  congr 1; ext x; exact setIntegral_Icc_eq _ hb

lemma intble_yx (ha : 0 ≤ a) (hb : 0 ≤ b) {f : ℝ × ℝ → E} (hf : IntegrableOn f (rect x₀ a y₀ b)) :
    IntervalIntegrable (fun y => ∫ x in x₀..x₀ + a, f (x, y)) volume y₀ (y₀ + b) := by
  rw [IntegrableOn, restrict_rect] at hf
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
  exact hf.integral_prod_right.congr (ae_of_all _ fun y => setIntegral_Icc_eq _ ha)

lemma intble_xy (ha : 0 ≤ a) (hb : 0 ≤ b) {f : ℝ × ℝ → E} (hf : IntegrableOn f (rect x₀ a y₀ b)) :
    IntervalIntegrable (fun x => ∫ y in y₀..y₀ + b, f (x, y)) volume x₀ (x₀ + a) := by
  rw [IntegrableOn, restrict_rect] at hf
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
  exact hf.integral_prod_left.congr (ae_of_all _ fun x => setIntegral_Icc_eq _ hb)

lemma intOn_rect {f : ℝ × ℝ → E} (hf : Continuous f) :
    IntegrableOn f (rect x₀ a y₀ b) :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

end fubini

section deriv
variable {v : ℝ × ℝ → ℂ}

lemma deriv_fibre_x {x y : ℝ} (hd : DifferentiableAt ℝ v (x, y)) :
    deriv (fun x => v (x, y)) x = fderiv ℝ v (x, y) (1, 0) := by
  have hγ : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hd.hasFDerivAt.comp_hasDerivAt x hγ).deriv

lemma deriv_fibre_y {x y : ℝ} (hd : DifferentiableAt ℝ v (x, y)) :
    deriv (fun y => v (x, y)) y = fderiv ℝ v (x, y) (0, 1) := by
  have hγ : HasDerivAt (fun y : ℝ => (x, y)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (hd.hasFDerivAt.comp_hasDerivAt y hγ).deriv

variable {K : NNReal}

/-- Rademacher, fibrewise in both orders. -/
lemma ae_fibre_diff (hv : LipschitzWith K v) :
    (∀ᵐ y, ∀ᵐ x, DifferentiableAt ℝ v (x, y)) ∧ (∀ᵐ x, ∀ᵐ y, DifferentiableAt ℝ v (x, y)) := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h := hv.ae_differentiableAt (μ := (volume : Measure (ℝ × ℝ)))
  rw [Measure.volume_eq_prod] at h
  have hm : MeasurableSet {z : ℝ × ℝ | DifferentiableAt ℝ v z} :=
    measurableSet_of_differentiableAt ℝ v
  have hxy : ∀ᵐ x, ∀ᵐ y, DifferentiableAt ℝ v (x, y) := (Measure.ae_prod_iff_ae_ae hm).1 h
  exact ⟨(Measure.ae_ae_comm (p := fun x y => DifferentiableAt ℝ v (x, y)) hm).1 hxy, hxy⟩

lemma ae_fibre_deriv_x (hv : LipschitzWith K v) (x₀ a : ℝ) :
    ∀ᵐ y, ∫ x in x₀..x₀ + a, ‖deriv (fun x => v (x, y)) x‖ ^ 2
      = ∫ x in x₀..x₀ + a, ‖fderiv ℝ v (x, y) (1, 0)‖ ^ 2 := by
  filter_upwards [(ae_fibre_diff hv).1] with y hy
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hy] with x hx _
  rw [deriv_fibre_x hx]

lemma ae_fibre_deriv_y (hv : LipschitzWith K v) (y₀ b : ℝ) :
    ∀ᵐ x, ∫ y in y₀..y₀ + b, ‖deriv (fun y => v (x, y)) y‖ ^ 2
      = ∫ y in y₀..y₀ + b, ‖fderiv ℝ v (x, y) (0, 1)‖ ^ 2 := by
  filter_upwards [(ae_fibre_diff hv).2] with x hx
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hx] with y hy _
  rw [deriv_fibre_y hy]

lemma integrableOn_fderiv_sq (hv : LipschitzWith K v) (e : ℝ × ℝ) (x₀ a y₀ b : ℝ) :
    IntegrableOn (fun z => ‖fderiv ℝ v z e‖ ^ 2) (rect x₀ a y₀ b) := by
  refine IntegrableOn.of_bound (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    ((measurable_fderiv_apply_const ℝ v e).norm.pow_const 2).aestronglyMeasurable
    (((K : ℝ) * ‖e‖) ^ 2) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : ‖fderiv ℝ v z e‖ ≤ K * ‖e‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hv) (norm_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

lemma lip_fibre_x (hv : LipschitzWith K v) (y x₀ a : ℝ) :
    ∃ K', LipschitzOnWith K' (fun x => v (x, y)) (Icc x₀ (x₀ + a)) :=
  ⟨K * 1, (hv.comp (LipschitzWith.prodMk_right y)).lipschitzOnWith⟩

lemma lip_fibre_y (hv : LipschitzWith K v) (x y₀ b : ℝ) :
    ∃ K', LipschitzOnWith K' (fun y => v (x, y)) (Icc y₀ (y₀ + b)) :=
  ⟨K * 1, (hv.comp (LipschitzWith.prodMk_left x)).lipschitzOnWith⟩

end deriv

section tensor

/-- `P (x, y) = Σ_{i ≤ m₁, j ≤ m₂} c i j xⁱ yʲ`. -/
def IsTensorPoly (m₁ m₂ : ℕ) (P : ℝ × ℝ → ℂ) : Prop :=
  ∃ c : ℕ → ℕ → ℂ, ∀ z : ℝ × ℝ, P z = ∑ i ∈ Finset.range (m₁ + 1), ∑ j ∈ Finset.range (m₂ + 1),
    c i j * (z.1 : ℂ) ^ i * (z.2 : ℂ) ^ j

variable {m₁ m₂ : ℕ}

lemma IsTensorPoly.add {P Q : ℝ × ℝ → ℂ} (hP : IsTensorPoly m₁ m₂ P) (hQ : IsTensorPoly m₁ m₂ Q) :
    IsTensorPoly m₁ m₂ (fun z => P z + Q z) := by
  obtain ⟨c, hc⟩ := hP; obtain ⟨d, hd⟩ := hQ
  refine ⟨fun i j => c i j + d i j, fun z => ?_⟩
  beta_reduce
  rw [hc, hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma IsTensorPoly.const_mul {P : ℝ × ℝ → ℂ} (e : ℂ) (hP : IsTensorPoly m₁ m₂ P) :
    IsTensorPoly m₁ m₂ (fun z => e * P z) := by
  obtain ⟨c, hc⟩ := hP
  refine ⟨fun i j => e * c i j, fun z => ?_⟩
  beta_reduce
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma isTensorPoly_zero : IsTensorPoly m₁ m₂ (fun _ => 0) := ⟨fun _ _ => 0, fun z => by simp⟩

lemma IsTensorPoly.sum {ι : Type*} (s : Finset ι) (F : ι → ℝ × ℝ → ℂ)
    (h : ∀ i ∈ s, IsTensorPoly m₁ m₂ (F i)) : IsTensorPoly m₁ m₂ (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isTensorPoly_zero : IsTensorPoly m₁ m₂ _)
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isTensorPoly_pf_mul (p q : ℝ[X]) (hp : p.natDegree < m₁ + 1) (hq : q.natDegree < m₂ + 1) :
    IsTensorPoly m₁ m₂ (fun z => pf p z.1 * pf q z.2) := by
  refine ⟨fun i j => (p.coeff i : ℂ) * (q.coeff j : ℂ), fun z => ?_⟩
  simp only [pf]
  rw [eval_eq_sum_range' hp, eval_eq_sum_range' hq]
  push_cast
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end tensor

end Karman.Wake.Poinc
