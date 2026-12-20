import Karman.TransportMap

/-! # The transport operator is linear in the base field

`transOp κ b … = −γ† ∘ β_b` (`TransportMap.lean`) for a real bounded measurable field b. Here:
`transOp (b₁ + b₂) = transOp b₁ + transOp b₂` and `transOp (c • b) = c • transOp b` (c real), for any choice
of the measurability and bound arguments. The frozen pencil at complex λ = z uses the base field
C(z) = Σ_k (z − λ_c)^k C_k with real fields C_k (`BaseData`: polynomials in λ − λ_c), so its transport block is
the complex combination Σ_k (z − λ_c)^k 𝒯(C_k) of real transport operators: holomorphic in z, and equal to
𝒯(C(l)) at real z = l by these lemmas.
-/

noncomputable section
namespace Karman.Wake
namespace VK
open MeasureTheory UniformSpace

variable (κ : ℝ) [Fact (0 < κ)]

lemma bvec_add (b₁ b₂ : Point → Idx → ℝ) (f : Field ℂ) (x : Point) :
    bvec (b₁ + b₂) f x = bvec b₁ f x + bvec b₂ f x := by
  ext p
  simp only [bvec_apply, Pi.add_apply, Complex.ofReal_add, PiLp.add_apply]
  ring

lemma bvec_smul (c : ℝ) (b : Point → Idx → ℝ) (f : Field ℂ) (x : Point) :
    bvec (c • b) f x = (c : ℂ) • bvec b f x := by
  ext p
  simp only [bvec_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, PiLp.smul_apply]
  ring

theorem β_add {b₁ b₂ : Point → Idx → ℝ} (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    {B₁ B₂ B : ℝ} (hB₁ : ∀ x k, |b₁ x k| ≤ B₁) (hB₂ : ∀ x k, |b₂ x k| ≤ B₂)
    (hb : Measurable (b₁ + b₂)) (hB : ∀ x k, |(b₁ + b₂) x k| ≤ B) (x : Vκ κ) :
    β κ (b₁ + b₂) hb B hB x = β κ b₁ hb₁ B₁ hB₁ x + β κ b₂ hb₂ B₂ hB₂ x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    change β κ (b₁ + b₂) hb B hB (toVκ κ u) =
      β κ b₁ hb₁ B₁ hB₁ (toVκ κ u) + β κ b₂ hb₂ B₂ hB₂ (toVκ κ u)
    rw [β_toVκ, β_toVκ, β_toVκ, β₀_apply, β₀_apply, β₀_apply]
    change (memLp_bvec hb hB u.lip).toLp _ =
      (memLp_bvec hb₁ hB₁ u.lip).toLp _ + (memLp_bvec hb₂ hB₂ u.lip).toLp _
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun y => bvec_add b₁ b₂ u.val y)

theorem β_smul (c : ℝ) {b : Point → Idx → ℝ} (hb : Measurable b) {B B' : ℝ}
    (hB : ∀ x k, |b x k| ≤ B) (hcb : Measurable (c • b)) (hB' : ∀ x k, |(c • b) x k| ≤ B')
    (x : Vκ κ) : β κ (c • b) hcb B' hB' x = (c : ℂ) • β κ b hb B hB x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    change β κ (c • b) hcb B' hB' (toVκ κ u) = (c : ℂ) • β κ b hb B hB (toVκ κ u)
    rw [β_toVκ, β_toVκ, β₀_apply, β₀_apply]
    change (memLp_bvec hcb hB' u.lip).toLp _ = (c : ℂ) • (memLp_bvec hb hB u.lip).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun y => bvec_smul c b u.val y)

/-- Additivity of the transport operator in the base field. -/
theorem transOp_add {b₁ b₂ : Point → Idx → ℝ} (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    {B₁ B₂ B : ℝ} (hB₁ : ∀ x k, |b₁ x k| ≤ B₁) (hB₂ : ∀ x k, |b₂ x k| ≤ B₂)
    (hb : Measurable (b₁ + b₂)) (hB : ∀ x k, |(b₁ + b₂) x k| ≤ B) :
    transOp κ (b₁ + b₂) hb B hB = transOp κ b₁ hb₁ B₁ hB₁ + transOp κ b₂ hb₂ B₂ hB₂ := by
  ext x
  simp only [transOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.comp_apply, β_add κ hb₁ hb₂ hB₁ hB₂ hb hB, map_add, neg_add]

/-- Real homogeneity of the transport operator in the base field. -/
theorem transOp_smul (c : ℝ) {b : Point → Idx → ℝ} (hb : Measurable b) {B B' : ℝ}
    (hB : ∀ x k, |b x k| ≤ B) (hcb : Measurable (c • b)) (hB' : ∀ x k, |(c • b) x k| ≤ B') :
    transOp κ (c • b) hcb B' hB' = (c : ℂ) • transOp κ b hb B hB := by
  ext x
  simp only [transOp, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.comp_apply, β_smul κ c hb hB hcb hB', map_smul, smul_neg]

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.transOp_add
#print axioms Karman.Wake.VK.transOp_smul
