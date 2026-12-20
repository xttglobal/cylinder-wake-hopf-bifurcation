import Karman.BaseBound
import Karman.TransportLinear

/-! # C¹ dependence of the transport block on a parameter

`variation` asks `ContDiffAt ℝ 1 W l` for the transport block W(s) = LC·𝒯(b(s)) of the real pencil. Since
𝒯 is linear in the field (`TransportLinear`) and ‖𝒯(b)‖ ≤ √(8B²/κ) when |b| ≤ B (`norm_transOp_le`), it is
enough that s ↦ b(s) is C¹ for the sup norm near l: differentiable at every point of a neighbourhood with a
derivative field b′(s), and b′ continuous there, both uniformly in almost every x (`contDiffAt_transOp`; a.e.
because `baseField` is cut off a null seam set that may move with the parameter).
The fields need not be continuous in x; only measurable and bounded, as `transOp` requires.
-/

noncomputable section
namespace Karman.Wake
namespace VK
open MeasureTheory Filter
open scoped Topology

variable (κ : ℝ) [Fact (0 < κ)]

omit [Fact (0 < κ)] in
theorem βC_nonneg (B : ℝ) : 0 ≤ βC κ B := Real.sqrt_nonneg _

theorem βC_of_nonneg {B : ℝ} (hB : 0 ≤ B) : βC κ B = Real.sqrt (8 / κ) * B := by
  have hκ : 0 < κ := Fact.out
  unfold βC
  rw [show 8 * B ^ 2 / κ = (8 / κ) * B ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hB]

/-- Operator bound of the transport block: ‖𝒯(b)‖ ≤ √(8B²/κ) when |b| ≤ B. -/
theorem norm_transOp_le (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B) :
    ‖transOp κ b hb B hB‖ ≤ βC κ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (βC_nonneg κ B) fun x => ?_
  have hγ : ‖ContinuousLinearMap.adjoint (γ κ)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      rw [one_mul]; exact norm_γ_le κ y
  calc ‖transOp κ b hb B hB x‖
      = ‖ContinuousLinearMap.adjoint (γ κ) (β κ b hb B hB x)‖ := by
        simp [transOp]
    _ ≤ ‖ContinuousLinearMap.adjoint (γ κ)‖ * ‖β κ b hb B hB x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (βC κ B * ‖x‖) := mul_le_mul hγ (norm_β_le κ b hb B hB x) (norm_nonneg _) zero_le_one
    _ = βC κ B * ‖x‖ := one_mul _

/-- `transOp` does not depend on the bound supplied. -/
theorem transOp_bound_irrel (b : Point → Idx → ℝ) (hb : Measurable b) {B₁ B₂ : ℝ}
    (hB₁ : ∀ x k, |b x k| ≤ B₁) (hB₂ : ∀ x k, |b x k| ≤ B₂) :
    transOp κ b hb B₁ hB₁ = transOp κ b hb B₂ hB₂ :=
  transOp_congr_ae κ hb hb hB₁ hB₂ (Filter.Eventually.of_forall fun _ => rfl)

/-- The combination b₁ − b₂ − c·b₃ of transport blocks is the block of the combined field; its norm is at most
√(8/κ)·D when the combined field is bounded by D almost everywhere. -/
theorem norm_transOp_comb_le {b₁ b₂ b₃ : Point → Idx → ℝ} (h₁ : Measurable b₁) (h₂ : Measurable b₂)
    (h₃ : Measurable b₃) {B₁ B₂ B₃ : ℝ} (hB₁ : ∀ x k, |b₁ x k| ≤ B₁) (hB₂ : ∀ x k, |b₂ x k| ≤ B₂)
    (hB₃ : ∀ x k, |b₃ x k| ≤ B₃) (c : ℝ) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ᵐ x ∂dx, ∀ k, |b₁ x k - b₂ x k - c * b₃ x k| ≤ D) :
    ‖transOp κ b₁ h₁ B₁ hB₁ - transOp κ b₂ h₂ B₂ hB₂ - (c : ℂ) • transOp κ b₃ h₃ B₃ hB₃‖ ≤
      Real.sqrt (8 / κ) * D := by
  set d : Point → Idx → ℝ := b₁ - b₂ - c • b₃ with hd
  have hdm : Measurable d := (h₁.sub h₂).sub (h₃.const_smul c)
  -- d is bounded by D off a null set; cut it there (same operator by `transOp_congr_ae`)
  set S : Set Point := ⋂ k : Idx, {x | |d x k| ≤ D} with hS
  have hSm : MeasurableSet S := MeasurableSet.iInter fun k =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_iff.1 hdm k)) measurable_const
  set e : Point → Idx → ℝ := S.indicator d with he
  have hem : Measurable e := hdm.indicator hSm
  have heB : ∀ x k, |e x k| ≤ D := fun x k => by
    by_cases hx : x ∈ S
    · rw [he, Set.indicator_of_mem hx]; exact Set.mem_iInter.1 hx k
    · rw [he, Set.indicator_of_notMem hx]; simpa using hD0
  have hed : d =ᵐ[dx] e := by
    filter_upwards [hD] with x hx
    have hxS : x ∈ S := Set.mem_iInter.2 fun k => by simpa [hd] using hx k
    rw [he, Set.indicator_of_mem hxS]
  have hdB : ∀ x k, |d x k| ≤ (B₁ + B₂ + |c| * B₃) := fun x k => by
    simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := abs_le.1 (hB₁ x k)
    have h2 := abs_le.1 (hB₂ x k)
    have h3 : |c * b₃ x k| ≤ |c| * B₃ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB₃ x k) (abs_nonneg c)
    have h3' := abs_le.1 h3
    exact abs_le.2 ⟨by linarith [h1.1, h2.2, h3'.2], by linarith [h1.2, h2.1, h3'.1]⟩
  -- b₁ = d + (b₂ + c • b₃)
  have hm23 : Measurable (b₂ + c • b₃) := h₂.add (h₃.const_smul c)
  have hB23 : ∀ x k, |(b₂ + c • b₃) x k| ≤ B₂ + |c| * B₃ := fun x k => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |b₂ x k + c * b₃ x k| ≤ |b₂ x k| + |c * b₃ x k| := abs_add_le _ _
      _ ≤ B₂ + |c| * B₃ := by
        rw [abs_mul]
        exact add_le_add (hB₂ x k) (mul_le_mul_of_nonneg_left (hB₃ x k) (abs_nonneg c))
  have hsplit : d + (b₂ + c • b₃) = b₁ := by
    funext x k; simp [hd]
  have hmsum : Measurable (d + (b₂ + c • b₃)) := hdm.add hm23
  have hBsum : ∀ x k, |(d + (b₂ + c • b₃)) x k| ≤ B₁ := by rw [hsplit]; exact hB₁
  have e1 : transOp κ b₁ h₁ B₁ hB₁ = transOp κ (d + (b₂ + c • b₃)) hmsum B₁ hBsum :=
    transOp_congr_ae κ h₁ hmsum hB₁ hBsum (Filter.Eventually.of_forall fun x => (congrFun hsplit x).symm)
  have e2 := transOp_add κ hdm hm23 hdB hB23 hmsum hBsum
  have hcm : Measurable (c • b₃) := h₃.const_smul c
  have hcB : ∀ x k, |(c • b₃) x k| ≤ |c| * B₃ := fun x k => by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB₃ x k) (abs_nonneg c)
  have e3 := transOp_add κ h₂ hcm hB₂ hcB hm23 hB23
  have e4 := transOp_smul κ c h₃ hB₃ hcm hcB
  have key : transOp κ b₁ h₁ B₁ hB₁ - transOp κ b₂ h₂ B₂ hB₂ - (c : ℂ) • transOp κ b₃ h₃ B₃ hB₃ =
      transOp κ d hdm (B₁ + B₂ + |c| * B₃) hdB := by
    rw [e1, e2, e3, e4]; abel
  rw [key, transOp_congr_ae κ hdm hem hdB heB hed, ← βC_of_nonneg κ hD0]
  exact norm_transOp_le κ e hem D heB

/-- **C¹ of the transport block from C¹ of the field in the essential-sup norm.** If on a neighbourhood u of l the
field s ↦ b s has, at every s ∈ u, the derivative field b′ s uniformly in a.e. x, and b′ is continuous on u
uniformly in a.e. x,
then s ↦ 𝒯(b s) is C¹ at l (operator norm). -/
theorem contDiffAt_transOp (b b' : ℝ → Point → Idx → ℝ) (hb : ∀ s, Measurable (b s))
    (hb' : ∀ s, Measurable (b' s)) (B B' : ℝ → ℝ) (hB : ∀ s x k, |b s x k| ≤ B s)
    (hB' : ∀ s x k, |b' s x k| ≤ B' s) {l : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 l)
    (hderiv : ∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k,
      |b s' x k - b s x k - (s' - s) * b' s x k| ≤ ε * |s' - s|)
    (hcont : ∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k, |b' s' x k - b' s x k| ≤ ε) :
    ContDiffAt ℝ 1 (fun s => transOp κ (b s) (hb s) (B s) (hB s)) l := by
  set T : ℝ → Vκ κ →L[ℂ] Vκ κ := fun s => transOp κ (b s) (hb s) (B s) (hB s)
  set T' : ℝ → Vκ κ →L[ℂ] Vκ κ := fun s => transOp κ (b' s) (hb' s) (B' s) (hB' s)
  have hK : 0 ≤ Real.sqrt (8 / κ) := Real.sqrt_nonneg _
  have hderT : ∀ s ∈ u, HasDerivAt T (T' s) s := by
    intro s hs
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hε' : 0 < ε / (Real.sqrt (8 / κ) + 1) := div_pos hε (by positivity)
    filter_upwards [hderiv s hs _ hε'] with s' hs'
    have h := norm_transOp_comb_le κ (hb s') (hb s) (hb' s) (hB s') (hB s) (hB' s) (s' - s)
      (mul_nonneg hε'.le (abs_nonneg _)) hs'
    have hcast : (s' - s) • T' s = ((s' - s : ℝ) : ℂ) • T' s := (Complex.coe_smul (s' - s) (T' s)).symm
    rw [hcast, Real.norm_eq_abs]
    calc ‖T s' - T s - ((s' - s : ℝ) : ℂ) • T' s‖
        ≤ Real.sqrt (8 / κ) * (ε / (Real.sqrt (8 / κ) + 1) * |s' - s|) := h
      _ ≤ ε * |s' - s| := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  have hcontT : ContinuousOn T' u := by
    intro s hs
    refine (Metric.continuousAt_iff'.2 fun ε hε => ?_).continuousWithinAt
    have hε' : 0 < ε / (2 * (Real.sqrt (8 / κ) + 1)) := div_pos hε (by positivity)
    filter_upwards [hcont s hs _ hε'] with s' hs'
    rw [dist_eq_norm]
    have hz : ∀ᵐ x ∂dx, ∀ k, |b' s' x k - b' s x k - 0 * b' s x k| ≤ ε / (2 * (Real.sqrt (8 / κ) + 1)) := by
      filter_upwards [hs'] with x hx k; simpa using hx k
    have h := norm_transOp_comb_le κ (hb' s') (hb' s) (hb' s) (hB' s') (hB' s) (hB' s) 0 hε'.le hz
    simp only [Complex.ofReal_zero, zero_smul, sub_zero] at h
    calc ‖T' s' - T' s‖ ≤ Real.sqrt (8 / κ) * (ε / (2 * (Real.sqrt (8 / κ) + 1))) := h
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  rw [contDiffAt_one_iff]
  refine ⟨fun s => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (T' s), u, hu, ?_, fun s hs =>
    (hderT s hs).hasFDerivAt⟩
  have hlip : ∀ s s', ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (T' s') -
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (T' s)‖ ≤ ‖T' s' - T' s‖ := by
    intro s s'
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun r => ?_
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (mul_comm _ _).le
  intro s hs
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hcontT s hs) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx hd
  have hxs := h hx hd
  rw [dist_eq_norm] at hxs ⊢
  exact lt_of_le_of_lt (hlip s x) hxs

/-- Control (must fail): a field that jumps in the parameter is not differentiable in the sup norm,
so `hderiv` excludes it: for the step field b s = 1 (s > 0), 0 (s ≤ 0) and any b′, the difference quotient
at 0 is unbounded. -/
theorem ctrl_step_not_deriv (b' : Point → Idx → ℝ) :
    ¬ (∀ ε > 0, ∀ᶠ s' in 𝓝 (0:ℝ), ∀ (x : Point) (k : Idx),
      |(if 0 < s' then (1:ℝ) else 0) - (if (0:ℝ) < 0 then 1 else 0) - (s' - 0) * b' x k| ≤ ε * |s' - 0|) := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h (1/2) (by norm_num))
  set M := |b' 0 0| + 1 with hM
  have hM0 : 0 < M := by positivity
  set s : ℝ := min (δ / 2) (1 / (4 * M)) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by positivity)
  have hsδ : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hk := hball hsδ 0 0
  simp only [hs0, if_true, lt_irrefl, if_false, sub_zero, abs_of_pos hs0] at hk
  have hsM : s * M ≤ 1 / 4 := by
    have : s ≤ 1 / (4 * M) := min_le_right _ _
    calc s * M ≤ 1 / (4 * M) * M := mul_le_mul_of_nonneg_right this hM0.le
      _ = 1 / 4 := by field_simp
  have hb : |s * b' 0 0| ≤ s * M := by
    rw [abs_mul, abs_of_pos hs0]; exact mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have : 1 - s * M ≤ |1 - s * b' 0 0| := by
    calc 1 - s * M ≤ 1 - |s * b' 0 0| := by linarith
      _ ≤ |1 - s * b' 0 0| := by
        have := abs_sub_abs_le_abs_sub 1 (s * b' 0 0); rw [abs_one] at this; linarith
  have hs1 : s ≤ 1 / 4 := by
    have : 1 ≤ M := by linarith [abs_nonneg (b' 0 0)]
    calc s ≤ 1 / (4 * M) := min_le_right _ _
      _ ≤ 1 / 4 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.norm_transOp_le
#print axioms Karman.Wake.VK.norm_transOp_comb_le
#print axioms Karman.Wake.VK.contDiffAt_transOp
#print axioms Karman.Wake.VK.ctrl_step_not_deriv
