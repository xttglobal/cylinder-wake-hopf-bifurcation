import Karman.MoveBounds
import Karman.L4Bound
import Karman.MassMap

/-!
# Transport pairing with one fixed trial field

* |⟨z, 𝒯(b)v⟩| ≤ ‖z‖·‖|b||v|‖_{2,Ω} for a trial field v and every z ∈ V_κ (density in z only): the form of the
  trial bounds sw0, sw6 of `move_pair` (v = U).
* |⟨z, 𝒯(b)v⟩| ≤ ‖D_z b‖_{2,Ω}·‖ι v‖ for a trial field z and every v ∈ V_κ, D_z = √2|sym∇z| (density in v):
  the form of sw1, sw7 (z = Z).
See `notes/lean/moving-weights-spec.md`.
-/

noncomputable section
namespace Karman.Wake.Move
namespace Sym
open MeasureTheory Complex Karman.Wake.VK
open scoped ComplexConjugate

section Op
variable (κ : ℝ) [hκ : Fact (0 < κ)]

theorem transOp_trial_le (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    (v : TestSol κ) (z : Vκ κ) :
    ‖inner ℂ z (transOp κ b hb B hB (toVκ κ v))‖ ≤
      ‖z‖ * Real.sqrt (∫ x, (b x 0 ^ 2 + b x 1 ^ 2) * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ∂dx) := by
  set c := Real.sqrt (∫ x, (b x 0 ^ 2 + b x 1 ^ 2) * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ∂dx)
  have hcl : IsClosed {w : UniformSpace.Completion (TestSol κ) |
      ‖inner ℂ (w : Vκ κ) (transOp κ b hb B hB (toVκ κ v))‖ ≤ ‖(w : Vκ κ)‖ * c} :=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_norm.mul continuous_const)
  refine UniformSpace.Completion.induction_on (p := fun w : UniformSpace.Completion (TestSol κ) =>
    ‖inner ℂ (w : Vκ κ) (transOp κ b hb B hB (toVκ κ v))‖ ≤ ‖(w : Vκ κ)‖ * c) z hcl fun w => ?_
  change ‖inner ℂ (toVκ κ w) (transOp κ b hb B hB (toVκ κ v))‖ ≤ ‖toVκ κ w‖ * c
  rw [norm_toVκ]
  exact transOp_test_le κ b hb B hB v w

/-- Pairing bound with the strain of y and the field b grouped together:
|∫ ⟨∇y, b⊗u + u⊗b⟩| ≤ ‖√2|sym∇y||b|‖₂ · ‖u‖₂ on trial fields. -/
theorem pair_int_le_left {y u : Field ℂ} (hy : LipSol y) (hu : LipSol u) {b : Point → Idx → ℝ}
    (hbm : ∀ k, Measurable fun x => b x k) {Bb : ℝ} (hB : ∀ x k, |b x k| ≤ Bb) :
    ‖∫ x, ∑ p : Idx × Idx, conj (partialD p.1 y x p.2) * bvec b u x p ∂dx‖ ≤
      Real.sqrt (∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2) * (b x 0 ^ 2 + b x 1 ^ 2) ∂dx) *
        Real.sqrt (∫ x, (‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2) ∂dx) := by
  set F := fun x => ∑ p : Idx × Idx, conj (partialD p.1 y x p.2) * bvec b u x p
  set Ss := fun x => ∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2
  have hSs0 : ∀ x, 0 ≤ Ss x := fun x =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb0 : ∀ x, 0 ≤ b x 0 ^ 2 + b x 1 ^ 2 := fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu0 : ∀ x, 0 ≤ ‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2 := fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  let p := fun x => Real.sqrt 2 * Real.sqrt (Ss x) * Real.sqrt (b x 0 ^ 2 + b x 1 ^ 2)
  let q := fun x => Real.sqrt (‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2)
  have hp2 : ∀ x, p x ^ 2 = 2 * Ss x * (b x 0 ^ 2 + b x 1 ^ 2) := fun x => by
    simp only [p, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (hSs0 x),
      Real.sq_sqrt (hb0 x)]
  have hq2 : ∀ x, q x ^ 2 = ‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2 := fun x => Real.sq_sqrt (hu0 x)
  have hSsm : Measurable Ss := by
    have hm : ∀ i k, Measurable (fun x => symD y x i k) := fun i k =>
      ((measurable_partialD y i k).add (measurable_partialD y k i)).div_const 2
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      ((hm i k).norm.pow_const 2)
  have hbsm : Measurable fun x => b x 0 ^ 2 + b x 1 ^ 2 :=
    ((hbm 0).pow_const 2).add ((hbm 1).pow_const 2)
  have hum : ∀ k, Measurable fun x => u x k := fun k =>
    ((continuous_apply k).comp hu.continuous).measurable
  have hBb : ∀ x, b x 0 ^ 2 + b x 1 ^ 2 ≤ 2 * Bb ^ 2 := fun x => by
    have h0 := sq_le_sq' (abs_le.1 (hB x 0)).1 (abs_le.1 (hB x 0)).2
    have h1 := sq_le_sq' (abs_le.1 (hB x 1)).1 (abs_le.1 (hB x 1)).2
    linarith
  have hSsI : Integrable Ss volume := integrable_symSq hy
  have hP2I : Integrable (fun x => 2 * Ss x * (b x 0 ^ 2 + b x 1 ^ 2)) dx := by
    refine Integrable.mono' ((hSsI.const_mul (4 * Bb ^ 2)).restrict (s := Ω))
      (((hSsm.const_mul 2).mul hbsm).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hSs0 x)) (hb0 x))]
    nlinarith [hSs0 x, hBb x, hb0 x]
  have hQ2I : Integrable (fun x => ‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2) dx := by
    refine (L4.integrable_sum_sq hu).restrict.congr (ae_of_all _ fun x => ?_)
    simp only [Fin.sum_univ_two]
  have hpm : AEStronglyMeasurable p dx :=
    (((hSsm.sqrt.const_mul _)).mul hbsm.sqrt).aestronglyMeasurable
  have hqm : AEStronglyMeasurable q dx :=
    ((((hum 0).norm.pow_const 2).add ((hum 1).norm.pow_const 2)).sqrt).aestronglyMeasurable
  have hp : MemLp p 2 dx := (memLp_two_iff_integrable_sq hpm).2
    (hP2I.congr (ae_of_all _ fun x => (hp2 x).symm))
  have hq : MemLp q 2 dx := (memLp_two_iff_integrable_sq hqm).2
    (hQ2I.congr (ae_of_all _ fun x => (hq2 x).symm))
  have hI0 : 0 ≤ ∫ x, 2 * Ss x * (b x 0 ^ 2 + b x 1 ^ 2) ∂dx :=
    integral_nonneg fun x => mul_nonneg (mul_nonneg (by norm_num) (hSs0 x)) (hb0 x)
  have hp' : ∫ x, p x ^ 2 ∂dx ≤
      Real.sqrt (∫ x, 2 * Ss x * (b x 0 ^ 2 + b x 1 ^ 2) ∂dx) ^ 2 := by
    rw [Real.sq_sqrt hI0]
    simp_rw [hp2]
    exact le_rfl
  have hh : ∀ᵐ x ∂dx, |‖F x‖| ≤ ‖p x‖ * ‖q x‖ := by
    filter_upwards [hy.2.2.2] with x hx
    rw [abs_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have h := pair_pt y u b x hx
    calc ‖F x‖ ≤ _ := h
      _ = p x * q x := by simp only [p, q]; ring
  have hc := cell_product dx (fun x => ‖F x‖) p q _ (Real.sqrt_nonneg _) hp hq hp' hh
  simp_rw [hq2] at hc
  calc ‖∫ x, F x ∂dx‖ ≤ ∫ x, ‖F x‖ ∂dx := norm_integral_le_integral_norm _
    _ ≤ |∫ x, ‖F x‖ ∂dx| := le_abs_self _
    _ ≤ _ := hc

/-- **Transport pairing with a fixed trial field on the left**: for a trial field z and every v ∈ V_κ,
|⟨z, 𝒯(b)v⟩| ≤ ‖√2|sym∇z||b|‖_{2,Ω} · ‖ι v‖. -/
theorem transOp_trial_left_le (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    (z : TestSol κ) (v : Vκ κ) :
    ‖inner ℂ (toVκ κ z) (transOp κ b hb B hB v)‖ ≤
      Real.sqrt (∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) * (b x 0 ^ 2 + b x 1 ^ 2) ∂dx) *
        ‖ι κ v‖ := by
  set c := Real.sqrt (∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) * (b x 0 ^ 2 + b x 1 ^ 2) ∂dx)
  have hcl : IsClosed {w : UniformSpace.Completion (TestSol κ) |
      ‖inner ℂ (toVκ κ z) (transOp κ b hb B hB (w : Vκ κ))‖ ≤ c * ‖ι κ (w : Vκ κ)‖} :=
    isClosed_le (continuous_const.inner (transOp κ b hb B hB).continuous).norm
      (continuous_const.mul (ι κ).continuous.norm)
  refine UniformSpace.Completion.induction_on (p := fun w : UniformSpace.Completion (TestSol κ) =>
    ‖inner ℂ (toVκ κ z) (transOp κ b hb B hB (w : Vκ κ))‖ ≤ c * ‖ι κ (w : Vκ κ)‖) v hcl fun u => ?_
  change ‖inner ℂ (toVκ κ z) (transOp κ b hb B hB (toVκ κ u))‖ ≤ c * ‖ι κ (toVκ κ u)‖
  rw [inner_transOp_toVκ, norm_neg, ι_toVκ, ι₀_apply]
  have h := pair_int_le_left z.lip u.lip (fun k => (measurable_pi_apply k).comp hb) hB
  simp only [Fintype.sum_prod_type, bvec_apply] at h
  have hn : Real.sqrt (∫ x, (‖u.val x 0‖ ^ 2 + ‖u.val x 1‖ ^ 2) ∂dx) = ‖ι₀ₗ κ u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (ι₀ₗ κ u)), norm_ι₀ₗ_sq]
    simp only [Fin.sum_univ_two]
  rw [hn] at h
  exact h

end Op
end Sym

#print axioms Sym.transOp_trial_le
#print axioms Sym.pair_int_le_left
#print axioms Sym.transOp_trial_left_le

end Karman.Wake.Move
