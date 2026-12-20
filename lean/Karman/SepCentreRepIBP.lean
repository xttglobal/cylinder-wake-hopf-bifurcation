import Karman.SepCentreRepConv

/-! # The centre operator on a stream field: the transport identity on V_κ

Part 3 of `notes/lean/factorisation/stream-briefs.md`, Module A. From the pointwise identity (P)
(`direct_full`), at any κ > 0 and for any `StreamHyp` stream Ψ with field v:

* `fl2_transFull`: the full-strip transport triple is square integrable (its velocity representative is a.e.
  `(λ_c/√κ)(Σᵢ∂ᵢGᵢⱼ − ∂ⱼh)`, Gᵢⱼ = bᵢvⱼ + vᵢbⱼ, h = b·v, b = `centreField λ_c`: bounded, compactly supported);
* `trans_int`: the pairing with a trial field u is `λ_c · (−∫ Σ conj(∂ᵢuⱼ) Gᵢⱼ)` (integration by parts,
  `ibp_transport`);
* `inner_em_trans`: ⟪em u, flatFeatureFull (transFull κ Ψ)⟫ = ⟪u, λ_c 𝒯(e₁ + C(λ_c)) v⟫ for every u ∈ V_κ.
-/

noncomputable section
namespace Karman.Wake
namespace SepRep
open MeasureTheory Set Filter Topology
open Karman.Wake.Stress Karman.Wake.BaseBound
open scoped ComplexConjugate Real NNReal

/-- The pointwise integrand of the pairing of a trial field `u` with a full-strip triple, at κ. -/
def flatPairK (κ : ℝ) (F : Flat) (u : Field ℂ) (x : Point) : ℂ :=
  conj (VK.curlAt u x) * curlFnFull F x +
    ((Real.sqrt κ : ℝ) : ℂ) * (conj (u x 0) * velFnFull F x 0 + conj (u x 1) * velFnFull F x 1)

/-- **The feature pairing as an integral** (full-strip map, any κ). -/
theorem inner_em_flatFeatureFull (κ : ℝ) [Fact (0 < κ)] {F : Flat} (hF : FL2Full F)
    (w : VK.TestSol κ) :
    inner ℂ (VK.em κ (VK.toVκ κ w)) (flatFeatureFull F) = ∫ x, flatPairK κ F w.val x ∂dx := by
  rw [flatFeatureFull_of hF, VK.em_apply, WithLp.prod_inner_apply]
  rw [VK.ι_toVκ, VK.ι₀_apply, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [curlMap_toVκ_ae_k κ w, MemLp.coeFn_toLp hF.1, MemLp.coeFn_toLp hF.2,
    Lp.coeFn_smul ((Real.sqrt κ : ℝ) : ℂ) (VK.ι₀ₗ κ w), VK.coeFn_ι₀ₗ κ w] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, Pi.smul_apply, h5, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [flatPairK, RCLike.inner_apply', VK.vec_apply, Complex.conj_ofReal]

/-! ## 1. The Cartesian products and their derivatives -/

/-- `Gᵢⱼ = bᵢvⱼ + vᵢbⱼ`, b = `centreField λ_c`, v the field of Ψ. -/
def Gs (Ψ : ℂ → ℂ) (c₀ : ℂ) (i j : Idx) : Point → ℂ := fun y =>
  (centreField LC y i : ℂ) * curlOf c2 (liftStream Ψ c₀) y j +
    curlOf c2 (liftStream Ψ c₀) y i * (centreField LC y j : ℂ)

/-- `h = b·v`. -/
def hs (Ψ : ℂ → ℂ) (c₀ : ℂ) : Point → ℂ := fun y =>
  ∑ i : Idx, (centreField LC y i : ℂ) * curlOf c2 (liftStream Ψ c₀) y i

/-- `Dⱼ = Σᵢ ∂ᵢGᵢⱼ − ∂ⱼh`. -/
def Ds (Ψ : ℂ → ℂ) (c₀ : ℂ) (j : Idx) (x : Point) : ℂ :=
  (∑ i : Idx, partialD i (Gs Ψ c₀ i j) x) - partialD j (hs Ψ c₀) x

lemma Ds_two (Ψ : ℂ → ℂ) (c₀ : ℂ) (j : Idx) : Ds Ψ c₀ j =
    fun x => (partialD 0 (Gs Ψ c₀ 0 j) x + partialD 1 (Gs Ψ c₀ 1 j) x) - partialD j (hs Ψ c₀) x :=
  funext fun x => by simp [Ds, Fin.sum_univ_two]

section Stream
variable {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
include h

lemma lip_Gs : ∃ K : ℝ≥0, (∀ i j, LipschitzWith K (Gs Ψ c₀ i j)) ∧ LipschitzWith K (hs Ψ c₀) := by
  obtain ⟨Kb, Bb, hbL, hbB⟩ := centreField_lipC
  obtain ⟨K, hG, hh⟩ := lip_products_k hbL hbB (streamField Ψ c₀ ξL h 1)
  exact ⟨K, hG, hh⟩

lemma V_far {y : Point} (hy : Real.exp ξL ≤ radius y) (j : Idx) :
    curlOf c2 (liftStream Ψ c₀) y j = 0 := by
  simp [curlOf, h.fderiv_liftStream_far hy]

lemma Gs_far {y : Point} (hy : Real.exp ξL ≤ radius y) (i j : Idx) : Gs Ψ c₀ i j y = 0 := by
  simp only [Gs, V_far h hy, mul_zero, zero_mul, add_zero]

lemma hs_far {y : Point} (hy : Real.exp ξL ≤ radius y) : hs Ψ c₀ y = 0 := by
  simp only [hs, V_far h hy, mul_zero, Finset.sum_const_zero]

end Stream

lemma continuous_radius_sr : Continuous radius :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

lemma partialD_far {f : Point → ℂ} {R : ℝ} (hf : ∀ y, R ≤ radius y → f y = 0) {x : Point}
    (hx : R < radius x) (i : Idx) : partialD i f x = 0 := by
  have hU : {y : Point | R < radius y} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_radius_sr).mem_nhds hx
  have e : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    filter_upwards [hU] with y hy
    exact hf y (le_of_lt hy)
  unfold partialD
  rw [e.fderiv_eq]
  simp

lemma Ds_far {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) {x : Point}
    (hx : Real.exp ξL < radius x) (j : Idx) : Ds Ψ c₀ j x = 0 := by
  rw [Ds_two]
  dsimp only
  rw [partialD_far (fun y hy => Gs_far h hy 0 j) hx, partialD_far (fun y hy => Gs_far h hy 1 j) hx,
    partialD_far (fun y hy => hs_far h hy) hx]
  ring

lemma norm_partialD_le' {f : Point → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) (i : Idx) (x : Point) :
    ‖partialD i f x‖ ≤ K := by
  unfold partialD
  have ha : ‖axis i‖ ≤ 1 := by fin_cases i <;> simp [axis]
  calc ‖fderiv ℝ f x (axis i)‖ ≤ ‖fderiv ℝ f x‖ * ‖axis i‖ := (fderiv ℝ f x).le_opNorm _
    _ ≤ K * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hf) ha (norm_nonneg _) K.2
    _ = K := mul_one _

lemma meas_partialD (f : Point → ℂ) (i : Idx) : Measurable (fun x => partialD i f x) := by
  unfold partialD
  exact measurable_fderiv_apply_const ℝ f (axis i)

lemma meas_Ds (Ψ : ℂ → ℂ) (c₀ : ℂ) (j : Idx) : Measurable (Ds Ψ c₀ j) := by
  rw [Ds_two]
  exact ((meas_partialD _ 0).add (meas_partialD _ 1)).sub (meas_partialD _ j)

lemma norm_Ds_le {Ψ : ℂ → ℂ} {c₀ : ℂ} {K : ℝ≥0} (hG : ∀ i j, LipschitzWith K (Gs Ψ c₀ i j))
    (hh : LipschitzWith K (hs Ψ c₀)) (j : Idx) (x : Point) : ‖Ds Ψ c₀ j x‖ ≤ 3 * K := by
  rw [Ds_two]
  calc ‖partialD 0 (Gs Ψ c₀ 0 j) x + partialD 1 (Gs Ψ c₀ 1 j) x - partialD j (hs Ψ c₀) x‖
      ≤ ‖partialD 0 (Gs Ψ c₀ 0 j) x‖ + ‖partialD 1 (Gs Ψ c₀ 1 j) x‖ + ‖partialD j (hs Ψ c₀) x‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ K + K + K := add_le_add (add_le_add (norm_partialD_le' (hG 0 j) 0 x)
        (norm_partialD_le' (hG 1 j) 1 x)) (norm_partialD_le' hh j x)
    _ = 3 * K := by ring

/-- A pair of bounded measurable functions vanishing outside a ball is in L²(Ω). -/
lemma memLp_pair {g0 g1 : Point → ℂ} (m0 : Measurable g0) (m1 : Measurable g1) {C R : ℝ}
    (b0 : ∀ x, ‖g0 x‖ ≤ C) (b1 : ∀ x, ‖g1 x‖ ≤ C) (s0 : ∀ x, R < radius x → g0 x = 0)
    (s1 : ∀ x, R < radius x → g1 x = 0) :
    MemLp (fun x => (WithLp.toLp 2 ![g0 x, g1 x] : EuclideanSpace ℂ Idx)) 2 dx := by
  set f := fun x => (WithLp.toLp 2 ![g0 x, g1 x] : EuclideanSpace ℂ Idx) with hf
  have hm : AEStronglyMeasurable f dx := by
    refine ((PiLp.continuous_toLp 2 (fun _ : Idx => ℂ)).measurable.comp
      (measurable_pi_lambda _ ?_)).aestronglyMeasurable
    intro k
    fin_cases k
    · simpa using m0
    · simpa using m1
  set S := Metric.closedBall (0 : Point) R
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hfS : f =ᵐ[dx] S.indicator f := by
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · have h' : R < ‖x‖ := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
      have hr : R < radius x := h'.trans_le (norm_le_radius x)
      have hz : f x = 0 := by
        ext k
        fin_cases k <;> simp [f, s0 x hr, s1 x hr]
      simp [Set.indicator, hx, hz]
  refine (memLp_congr_ae hfS).2 ((memLp_indicator_iff_restrict hS).2 ?_)
  haveI : IsFiniteMeasure (dx.restrict S) := isFiniteMeasure_restrict.2
    (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le Ω S) measure_closedBall_lt_top))
  refine MemLp.of_bound hm.restrict (C + C) (ae_of_all _ fun x => ?_)
  refine (norm_euc2_le _).trans (add_le_add ?_ ?_)
  · simpa [f] using b0 x
  · simpa [f] using b1 x

/-! ## 2. Square integrability and the integral identity -/

section Main
variable (κ : ℝ) [Fact (0 < κ)] {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
include h

lemma direct_Ds {x : Point} (hg : goodS Ψ c₀ x) :
    ((Real.sqrt κ : ℝ) : ℂ) * velFnFull (transFull κ Ψ) x 0 = (LC : ℂ) * Ds Ψ c₀ 0 x ∧
    ((Real.sqrt κ : ℝ) : ℂ) * velFnFull (transFull κ Ψ) x 1 = (LC : ℂ) * Ds Ψ c₀ 1 x :=
  direct_full κ h hg

/-- **The full-strip transport triple is square integrable.** -/
theorem fl2_transFull : FL2Full (transFull κ Ψ) := by
  obtain ⟨K, hG, hh⟩ := lip_Gs h
  refine ⟨by rw [curlFnFull_transFull]; exact MemLp.zero, ?_⟩
  set c : ℂ := (LC : ℂ) / ((Real.sqrt κ : ℝ) : ℂ) with hc
  have hmem : MemLp (fun x => (WithLp.toLp 2 ![c * Ds Ψ c₀ 0 x, c * Ds Ψ c₀ 1 x] :
      EuclideanSpace ℂ Idx)) 2 dx :=
    memLp_pair (measurable_const.mul (meas_Ds Ψ c₀ 0)) (measurable_const.mul (meas_Ds Ψ c₀ 1))
      (C := ‖c‖ * (3 * K)) (R := Real.exp ξL)
      (fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_Ds_le hG hh 0 x) (norm_nonneg _))
      (fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_Ds_le hG hh 1 x) (norm_nonneg _))
      (fun x hx => by rw [Ds_far h hx, mul_zero]) (fun x hx => by rw [Ds_far h hx, mul_zero])
  refine hmem.ae_eq ?_
  have hs : ((Real.sqrt κ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Fact.out : 0 < κ)).ne'
  have hinv : (((Real.sqrt κ : ℝ) : ℂ))⁻¹ * ((Real.sqrt κ : ℝ) : ℂ) = 1 := inv_mul_cancel₀ hs
  filter_upwards [ae_goodS h] with x hg
  obtain ⟨e0, e1⟩ := direct_Ds κ h hg
  ext k
  fin_cases k
  · show c * Ds Ψ c₀ 0 x = velFnFull (transFull κ Ψ) x 0
    rw [hc]
    linear_combination (velFnFull (transFull κ Ψ) x 0) * hinv - (((Real.sqrt κ : ℝ) : ℂ))⁻¹ * e0
  · show c * Ds Ψ c₀ 1 x = velFnFull (transFull κ Ψ) x 1
    rw [hc]
    linear_combination (velFnFull (transFull κ Ψ) x 1) * hinv - (((Real.sqrt κ : ℝ) : ℂ))⁻¹ * e1

/-- **The pairing with a trial field, by integration by parts.** -/
theorem trans_int (u : VK.TestSol κ) :
    ∫ x, flatPairK κ (transFull κ Ψ) u.val x ∂dx =
      (LC : ℂ) * (-∫ x, ∑ i : Idx, ∑ j : Idx, conj (partialD i u.val x j) * Gs Ψ c₀ i j x ∂dx) := by
  obtain ⟨K, hG, hh⟩ := lip_Gs h
  have hI := ibp_transport (G := Gs Ψ c₀) (K := fun _ _ => K) u.lip hG hh
  have hpt : ∀ᵐ x ∂dx, flatPairK κ (transFull κ Ψ) u.val x = (LC : ℂ) * ∑ j : Idx,
      conj (u.val x j) * ((∑ i : Idx, partialD i (Gs Ψ c₀ i j) x) - partialD j (hs Ψ c₀) x) := by
    filter_upwards [ae_goodS h] with x hg
    obtain ⟨e0, e1⟩ := direct_Ds κ h hg
    simp only [Ds] at e0 e1
    rw [flatPairK, curlFnFull_transFull]
    simp only [Pi.zero_apply, mul_zero, zero_add, Fin.sum_univ_two] at e0 e1 ⊢
    linear_combination conj (u.val x 0) * e0 + conj (u.val x 1) * e1
  have e3 : ∫ x, ∑ j : Idx, conj (u.val x j) *
        ((∑ i : Idx, partialD i (Gs Ψ c₀ i j) x) - partialD j (hs Ψ c₀) x) ∂dx =
      ∫ x, ∑ j : Idx, conj (u.val x j) *
        ((∑ i : Idx, partialD i (Gs Ψ c₀ i j) x) - partialD j (hs Ψ c₀) x) := by
    rw [dx]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    simp [u.lip.2.2.1 x hx]
  have e2 : ∫ x, ∑ i : Idx, ∑ j : Idx, conj (partialD i u.val x j) * Gs Ψ c₀ i j x ∂dx =
      ∫ x, ∑ i : Idx, ∑ j : Idx, conj (partialD i u.val x j) * Gs Ψ c₀ i j x := by
    rw [dx]
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [ae_ne_circle] with x hx hxΩ
    have hlt : radius x < 1 := by
      simp only [Ω, mem_setOf_eq, not_lt] at hxΩ
      exact lt_of_le_of_ne hxΩ hx
    simp [VK.partialD_eq_zero_of_lt u.lip hlt]
  rw [integral_congr_ae hpt, integral_const_mul, e3, hI, e2]

omit h in
/-- The transport form of `baseTransportK` on trial fields, with the global representative. -/
lemma inner_baseTransportK_test (u v : VK.TestSol κ) :
    inner ℂ (VK.toVκ κ u) (Freq.baseTransportK κ LC (VK.toVκ κ v)) =
      -∫ x, ∑ i : Idx, ∑ j : Idx, conj (partialD i u.val x j) *
        ((centreField LC x i : ℂ) * v.val x j + v.val x i * (centreField LC x j : ℂ)) ∂dx := by
  obtain ⟨hm, B, hB, Kb, -, hrep⟩ := centreField_data'
  rw [baseTransportK_eq' κ (hm := hm) (hB := hB) hrep, VK.inner_transOp_toVκ]

theorem inner_em_trans_test (u : VK.TestSol κ) :
    inner ℂ (VK.em κ (VK.toVκ κ u)) (flatFeatureFull (transFull κ Ψ)) =
      inner ℂ (VK.toVκ κ u) (((LC : ℂ) • Freq.baseTransportK κ LC)
        (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  rw [inner_em_flatFeatureFull κ (fl2_transFull κ h) u, trans_int κ h u,
    ContinuousLinearMap.smul_apply, inner_smul_right, inner_baseTransportK_test κ u]
  all_goals rfl

/-- **The transport identity on V_κ**: ⟪em u, flatFeatureFull (transFull κ Ψ)⟫ = ⟪u, λ_c 𝒯(e₁ + C(λ_c)) v⟫. -/
theorem inner_em_trans (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeatureFull (transFull κ Ψ)) =
      inner ℂ u (((LC : ℂ) • Freq.baseTransportK κ LC) (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((VK.em κ).continuous.inner continuous_const) (continuous_id.inner continuous_const)
  | ih w => exact inner_em_trans_test κ h w

end Main

end SepRep
end Karman.Wake

#print axioms Karman.Wake.SepRep.inner_em_flatFeatureFull
#print axioms Karman.Wake.SepRep.fl2_transFull
#print axioms Karman.Wake.SepRep.trans_int
#print axioms Karman.Wake.SepRep.inner_em_trans
