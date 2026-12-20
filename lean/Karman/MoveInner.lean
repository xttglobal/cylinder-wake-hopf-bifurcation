import Karman.MoveBounds
import Karman.L4Bound

/-!
# The inner transport pairing in L⁴ form, on all of V_κ

|⟨z, 𝒯(b)v⟩| ≤ ‖z‖ · A · (8κ)^{-1/4} · ‖v‖ whenever ∫_Ω |b|⁴ ≤ A⁴ (b real, bounded, measurable).

This is the step "‖g′x‖_{2,D} ≤ ‖g′‖_{4,D}‖x‖₄, ‖x‖₄ ≤ (8κ)^{-1/4}‖x‖" of the paper's movement bound
(`move_pair`'s product bound ‖P x y‖ ≤ 92‖x‖‖y‖, with b = g′1_D and A = C₄√R₁‖∇g′‖_{2,D}). Proof: on trial
fields `transOp_test_le`, then Hölder in the AM–GM form |b|²|v|² ≤ (Q/2P)|b|⁴ + (P/2Q)|v|⁴ with P = A²,
Q = (8κ)^{-1/2}‖v‖² + δ (δ > 0 avoids the case v = 0), `l4_testSol_norm`, and δ → 0; then density.
-/

noncomputable section
namespace Karman.Wake.Move
namespace Sym
open MeasureTheory Complex Karman.Wake.VK Karman.Wake.L4

section Op
variable (κ : ℝ) [hκ : Fact (0 < κ)]

/-- ∫ |b|²|v|² ≤ A²·(8κ)^{-1/2}·‖v‖² on trial fields, from ∫|b|⁴ ≤ A⁴. -/
theorem int_bv_le (b : Point → Idx → ℝ) (hb : Measurable b) {A : ℝ} (hA : 0 < A)
    (hbi : Integrable (fun x => (b x 0 ^ 2 + b x 1 ^ 2) ^ 2) dx)
    (hb4 : ∫ x, (b x 0 ^ 2 + b x 1 ^ 2) ^ 2 ∂dx ≤ A ^ 4) (v : TestSol κ) :
    ∫ x, (b x 0 ^ 2 + b x 1 ^ 2) * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ∂dx ≤
      A ^ 2 * (cL4 κ ^ 2 * ‖v‖ ^ 2) := by
  set P := A ^ 2 with hP
  set R := cL4 κ ^ 2 * ‖v‖ ^ 2 with hR
  have hP0 : 0 < P := pow_pos hA 2
  have hR0 : 0 ≤ R := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- ∫ |v|⁴ ≤ R²
  have hv4 : ∫ x, (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ^ 2 ∂dx ≤ R ^ 2 := by
    have h := l4_testSol_norm κ v
    simp only [Fin.sum_univ_two] at h
    have hc : cL4 κ ^ 4 = (8 * κ)⁻¹ := cL4_pow κ
    have : ‖v‖ ^ 4 / (8 * κ) = R ^ 2 := by
      rw [hR, mul_pow, ← pow_mul, ← pow_mul, show 2 * 2 = 4 from rfl, hc, div_eq_inv_mul]
    linarith
  have hvi : Integrable (fun x => (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ^ 2) dx := by
    obtain ⟨K, hK⟩ := nrm_lip v.lip
    refine (integrable_pow_four hK (nrm_cpt v.lip)).restrict.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, nrm_sq, Fin.sum_univ_two]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set Q := R + δ / P with hQ
  have hdP : 0 < δ / P := div_pos hδ hP0
  have hQ0 : 0 < Q := by rw [hQ]; linarith
  have hpt : ∀ x, (b x 0 ^ 2 + b x 1 ^ 2) * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ≤
      Q / (2 * P) * (b x 0 ^ 2 + b x 1 ^ 2) ^ 2 +
        P / (2 * Q) * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ^ 2 := fun x => by
    set X := b x 0 ^ 2 + b x 1 ^ 2
    set Y := ‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2
    have key : Q / (2 * P) * X ^ 2 + P / (2 * Q) * Y ^ 2 - X * Y = (Q * X - P * Y) ^ 2 / (2 * P * Q) := by
      field_simp
      ring
    have : 0 ≤ (Q * X - P * Y) ^ 2 / (2 * P * Q) := by positivity
    linarith
  have hint := integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (add_nonneg (sq_nonneg (b x 0)) (sq_nonneg (b x 1)))
      (add_nonneg (sq_nonneg ‖v.val x 0‖) (sq_nonneg ‖v.val x 1‖)))
    ((hbi.const_mul (Q / (2 * P))).add (hvi.const_mul (P / (2 * Q)))) (ae_of_all _ hpt)
  simp only [Pi.add_apply] at hint
  rw [integral_add (hbi.const_mul _) (hvi.const_mul _), integral_const_mul, integral_const_mul] at hint
  have h1 : Q / (2 * P) * ∫ x, (b x 0 ^ 2 + b x 1 ^ 2) ^ 2 ∂dx ≤ Q / (2 * P) * P ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hP, ← pow_mul]
    exact hb4
  have h2 : P / (2 * Q) * ∫ x, (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ^ 2 ∂dx ≤ P / (2 * Q) * Q ^ 2 := by
    refine mul_le_mul_of_nonneg_left (hv4.trans ?_) (by positivity)
    exact pow_le_pow_left₀ hR0 (by rw [hQ]; linarith) 2
  have h3 : Q / (2 * P) * P ^ 2 + P / (2 * Q) * Q ^ 2 = P * R + δ := by
    rw [hQ]; field_simp; ring
  linarith

/-- **Inner transport pairing on V_κ, L⁴ form.** If ∫_Ω |b|⁴ ≤ A⁴, then
|⟨z, 𝒯(b)v⟩| ≤ A·(8κ)^{-1/4}·‖z‖·‖v‖ for all v, z ∈ V_κ. -/
theorem transOp_le_L4 (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    {A : ℝ} (hA : 0 < A) (hbi : Integrable (fun x => (b x 0 ^ 2 + b x 1 ^ 2) ^ 2) dx)
    (hb4 : ∫ x, (b x 0 ^ 2 + b x 1 ^ 2) ^ 2 ∂dx ≤ A ^ 4) (v z : Vκ κ) :
    ‖inner ℂ z (transOp κ b hb B hB v)‖ ≤ A * cL4 κ * ‖z‖ * ‖v‖ := by
  have hcl : IsClosed {p : UniformSpace.Completion (TestSol κ) × UniformSpace.Completion (TestSol κ) |
      ‖inner ℂ (p.2 : Vκ κ) (transOp κ b hb B hB p.1)‖ ≤ A * cL4 κ * ‖(p.2 : Vκ κ)‖ * ‖(p.1 : Vκ κ)‖} := by
    refine isClosed_le ?_ ?_
    · exact (continuous_snd.inner ((transOp κ b hb B hB).continuous.comp continuous_fst)).norm
    · exact (continuous_const.mul continuous_snd.norm).mul continuous_fst.norm
  refine UniformSpace.Completion.induction_on₂ (p := fun v z : UniformSpace.Completion (TestSol κ) =>
    ‖inner ℂ (z : Vκ κ) (transOp κ b hb B hB v)‖ ≤ A * cL4 κ * ‖(z : Vκ κ)‖ * ‖(v : Vκ κ)‖) v z hcl
    fun u w => ?_
  change ‖inner ℂ (toVκ κ w) (transOp κ b hb B hB (toVκ κ u))‖ ≤
    A * cL4 κ * ‖toVκ κ w‖ * ‖toVκ κ u‖
  rw [norm_toVκ, norm_toVκ]
  refine (transOp_test_le κ b hb B hB u w).trans ?_
  have hI := int_bv_le κ b hb hA hbi hb4 u
  have hc := cL4_nonneg κ
  have hs : Real.sqrt (∫ x, (b x 0 ^ 2 + b x 1 ^ 2) * (‖u.val x 0‖ ^ 2 + ‖u.val x 1‖ ^ 2) ∂dx) ≤
      A * cL4 κ * ‖u‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ A ^ 2 * (cL4 κ ^ 2 * ‖u‖ ^ 2) := hI
      _ = (A * cL4 κ * ‖u‖) ^ 2 := by ring
  calc ‖w‖ * Real.sqrt _ ≤ ‖w‖ * (A * cL4 κ * ‖u‖) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = A * cL4 κ * ‖w‖ * ‖u‖ := by ring

end Op
end Sym

#print axioms Sym.int_bv_le
#print axioms Sym.transOp_le_L4

end Karman.Wake.Move
