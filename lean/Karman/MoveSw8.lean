import Karman.MoveSw0

/-!
# Both arguments trial fields: ‖⟨Z, 𝒯(b) U⟩‖ ≤ ∫ D_Z |b| |U|, and the slot sw8

For trial fields Z, U and a bounded measurable real b, the pairing is bounded by the integral of the pointwise
bound `pair_pt` (D_Z = √2|sym∇Z|); the integrand is bounded with compact support, so integrable. Slot sw8:
with b = 1_O g′ and |g′|² ≤ β² on O, ‖⟨Z, 𝒯(1_O g′) U⟩‖ ≤ |β| ∫_O D_Z |U|.
-/

noncomputable section
namespace Karman.Wake.Move.Sym
open MeasureTheory Complex Karman.Wake.VK Set Filter
open scoped ComplexConjugate

variable (κ : ℝ) [hκ : Fact (0 < κ)]

/-- The pointwise integrand of the both-trial bound. -/
def bothInt (Z U : Field ℂ) (b : Point → Idx → ℝ) (x : Point) : ℝ :=
  (Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖symD Z x i k‖ ^ 2)) *
    (Real.sqrt (b x 0 ^ 2 + b x 1 ^ 2) * Real.sqrt (‖U x 0‖ ^ 2 + ‖U x 1‖ ^ 2))

lemma bothInt_nonneg (Z U : Field ℂ) (b : Point → Idx → ℝ) (x : Point) : 0 ≤ bothInt Z U b x := by
  unfold bothInt; positivity

lemma integrable_bothInt {Z U : Field ℂ} (hZ : LipSol Z) (hU : LipSol U) {b : Point → Idx → ℝ}
    (hb : Measurable b) {B : ℝ} (hB : ∀ x k, |b x k| ≤ B) : Integrable (bothInt Z U b) dx := by
  obtain ⟨C, hC⟩ := hZ.bound_partialD
  obtain ⟨CU, hCU⟩ := hU.bound
  have hsd : ∀ x i k, ‖symD Z x i k‖ ≤ C := fun x i k => by
    unfold symD
    rw [norm_div, Complex.norm_ofNat]
    have := norm_add_le (partialD i Z x k) (partialD k Z x i)
    linarith [hC i k x, hC k i x]
  have hUc : Continuous U := hU.continuous
  have hm : Measurable (bothInt Z U b) := by
    unfold bothInt
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (measurable_symD Z i k).norm.pow_const 2).sqrt).mul
      ((((hb.eval (a := 0)).pow_const 2).add ((hb.eval (a := 1)).pow_const 2)).sqrt.mul ?_)
    exact ((((continuous_apply 0).comp hUc).norm.pow 2).add
      (((continuous_apply 1).comp hUc).norm.pow 2)).sqrt.measurable
  refine Integrable.restrict (integrable_of_bounded_cpt_re (C := Real.sqrt 2 * Real.sqrt (4 * C ^ 2) *
      (Real.sqrt (2 * B ^ 2) * Real.sqrt (2 * CU ^ 2))) hm.aestronglyMeasurable (fun x => ?_)
      hU.2.1 (fun x hx => ?_))
  · rw [Real.norm_of_nonneg (bothInt_nonneg _ _ _ _)]
    unfold bothInt
    have hS : ∑ i : Idx, ∑ k : Idx, ‖symD Z x i k‖ ^ 2 ≤ 4 * C ^ 2 := by
      simp only [Fin.sum_univ_two]
      have h0 := fun i k => pow_le_pow_left₀ (norm_nonneg _) (hsd x i k) 2
      linarith [h0 0 0, h0 0 1, h0 1 0, h0 1 1]
    have hb2 : ∀ k, b x k ^ 2 ≤ B ^ 2 := fun k => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x k) 2
    have hu2 : ∀ k, ‖U x k‖ ^ 2 ≤ CU ^ 2 := fun k => pow_le_pow_left₀ (norm_nonneg _) (hCU k x) 2
    gcongr
    · linarith [hb2 0, hb2 1]
    · linarith [hu2 0, hu2 1]
  · have h0 : U x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [bothInt, h0]

theorem transOp_both_le (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    (Z U : TestSol κ) :
    ‖inner ℂ (toVκ κ Z) (transOp κ b hb B hB (toVκ κ U))‖ ≤ ∫ x, bothInt Z.val U.val b x ∂dx := by
  rw [inner_transOp_toVκ, norm_neg]
  refine norm_integral_le_of_norm_le (integrable_bothInt Z.lip U.lip hb hB) ?_
  filter_upwards [Z.lip.2.2.2] with x hdiv
  have h := pair_pt Z.val U.val b x hdiv
  rw [Fintype.sum_prod_type] at h
  simpa only [bvec_apply, bothInt] using h

/-- Slot sw8: ‖⟨Z, 𝒯(1_O g′) U⟩‖ ≤ |β| ∫_O D_Z |U| when |g′|² ≤ β² on O. -/
theorem sw8_route (φ : Point → Idx → ℝ) (hb : Measurable (innerSetᶜ.indicator φ)) (B : ℝ)
    (hB : ∀ x k, |innerSetᶜ.indicator φ x k| ≤ B) (Z U : TestSol κ) {β : ℝ}
    (hout : ∀ x, x ∉ innerSet → φ x 0 ^ 2 + φ x 1 ^ 2 ≤ β ^ 2) :
    ‖inner ℂ (toVκ κ Z) (transOp κ (innerSetᶜ.indicator φ) hb B hB (toVκ κ U))‖ ≤
      |β| * ∫ x in innerSetᶜ, (Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2)) *
        Real.sqrt (‖U.val x 0‖ ^ 2 + ‖U.val x 1‖ ^ 2) ∂dx := by
  refine (transOp_both_le κ _ hb B hB Z U).trans ?_
  have hms := measurableSet_innerSet.compl
  set g : Point → ℝ := fun x => (Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2)) *
    Real.sqrt (‖U.val x 0‖ ^ 2 + ‖U.val x 1‖ ^ 2) with hg
  have hgi : Integrable (fun x => |β| * innerSetᶜ.indicator g x) dx := by
    have h1 := integrable_bothInt Z.lip U.lip (b := fun x k => if k = 0 then 1 else 0)
      (measurable_pi_lambda _ fun k => measurable_const) (B := 1)
      (fun x k => by split_ifs <;> norm_num)
    have he : bothInt Z.val U.val (fun x k => if k = 0 then 1 else 0) = g := by
      funext x; simp [bothInt, hg]
    rw [he] at h1
    exact ((integrable_indicator_iff hms).2 h1.integrableOn).const_mul _
  calc ∫ x, bothInt Z.val U.val (innerSetᶜ.indicator φ) x ∂dx
      ≤ ∫ x, |β| * innerSetᶜ.indicator g x ∂dx := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => bothInt_nonneg _ _ _ _) hgi
          (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ innerSetᶜ
        · simp only [bothInt, Set.indicator_of_mem hx, hg]
          have hs : Real.sqrt (φ x 0 ^ 2 + φ x 1 ^ 2) ≤ |β| := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hout x hx)
          have h0 : 0 ≤ Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2) := by positivity
          have h1 : 0 ≤ Real.sqrt (‖U.val x 0‖ ^ 2 + ‖U.val x 1‖ ^ 2) := Real.sqrt_nonneg _
          calc _ = (Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2)) *
                Real.sqrt (‖U.val x 0‖ ^ 2 + ‖U.val x 1‖ ^ 2) * Real.sqrt (φ x 0 ^ 2 + φ x 1 ^ 2) := by ring
            _ ≤ _ * |β| := mul_le_mul_of_nonneg_left hs (mul_nonneg h0 h1)
            _ = _ := by ring
        · simp [bothInt, Set.indicator_of_notMem hx]
    _ = |β| * ∫ x in innerSetᶜ, g x ∂dx := by
        rw [integral_const_mul, integral_indicator hms]

#print axioms transOp_both_le
#print axioms sw8_route

end Karman.Wake.Move.Sym
