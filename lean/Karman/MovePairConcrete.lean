import Karman.Movement
import Karman.MoveInner
import Karman.MovePairScalar
import Karman.MassMap

/-!
# `move_pair` data for the concrete movement

The movement of the concrete pencils is λ_c·𝒯(g′) (`movement_concrete`). Split g′ at R₁ = 1600:
g′ = g′1_D + g′1_O with D = {r < 1600} (inside Ω this is the paper's 1 < r < R₁) and O its complement. Then
`move_pair`'s data holds in the scalar design (`move_pair_scalar`) with W₁ = 𝒯(g′1_D), W₂ = 𝒯(g′1_O), and

* the two product bounds are proved here:
  ‖⟨y, W₁x⟩‖ ≤ 92·a‖x‖‖y‖ from ∫_D |g′|⁴ ≤ (66.5a)⁴ (the C₄ inequality, paper: ‖g′‖_{4,D} ≤ C₄√R₁‖∇g′‖_{2,D},
  C₄√R₁ < 66.5) through `transOp_le_L4` and 66.5·(8κ)^{-1/4} ≤ 92;
  ‖⟨y, W₂x⟩‖ ≤ b‖x‖‖y‖/.186 from |g′| ≤ b on O through `transOp_le_mass`, ‖ι x‖ ≤ ‖x‖/√κ and √κ > .186;
* the six trial bounds (sw 0, 1, 2, 6, 7, 8) remain hypotheses, stated as pairings with W₁, W₂.
-/

namespace Karman.Wake
open MeasureTheory Filter
open scoped Topology

/-- The inner region r < R₁ = 1600. -/
def innerSet : Set Point := {x | radius x < 1600}

lemma measurableSet_innerSet : MeasurableSet innerSet := by
  have hc : Continuous radius := by
    unfold radius; fun_prop
  exact measurableSet_lt hc.measurable measurable_const

/-- 66.5·(8κ)^{-1/4} ≤ 92 at κ = `rotKappa 1` (paper: 66.5/(8κ)^{1/4} < 92). -/
lemma cL4_rot_le : 66.5 * L4.cL4 (rotKappa 1) ≤ 92 := by
  have hc : L4.cL4 (rotKappa 1) ^ 4 = (8 * rotKappa 1)⁻¹ := L4.cL4_pow (rotKappa 1)
  have h0 : 0 ≤ L4.cL4 (rotKappa 1) := L4.cL4_nonneg (rotKappa 1)
  have h4 : (66.5 * L4.cL4 (rotKappa 1)) ^ 4 ≤ (92 : ℝ) ^ 4 := by
    rw [mul_pow, hc]; norm_num [rotKappa]
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h4

/-- 1/√κ ≤ 1/.186 at κ = `rotKappa 1`. -/
lemma inv_sqrt_rot_le : 1 / Real.sqrt (rotKappa 1) ≤ 1 / 0.186 := by
  have h := massScale_gt
  unfold massScale at h
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- **`move_pair` data for the concrete movement.** The movement identity and both product bounds are proved;
the six trial bounds are the hypotheses `hUZ`, `hZ`, `hU`, stated as pairings with W₁ = 𝒯(g′1_D),
W₂ = 𝒯(g′1_O). -/
theorem move_pair_concrete (TA : TrialData.TrialArchive) (g : ℝ → Point → Idx → ℝ) {l : ℝ} (hl : 0 < l)
    (g' : Point → Idx → ℝ) (hg'm : Measurable g') {B : ℝ} (hg'B : ∀ x k, |g' x k| ≤ B)
    (hder : HasDerivAt (fun s => transOpOf (g s)) (transOpOf g') l)
    (hWf : DifferentiableAt ℂ (fun z => frozenWae (g l) l z) (l : ℂ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hinI : Integrable (fun x => (innerSet.indicator g' x 0 ^ 2 + innerSet.indicator g' x 1 ^ 2) ^ 2) dx)
    (hin : ∫ x, (innerSet.indicator g' x 0 ^ 2 + innerSet.indicator g' x 1 ^ 2) ^ 2 ∂dx ≤ (66.5 * a) ^ 4)
    (hout : ∀ x, x ∉ innerSet → g' x 0 ^ 2 + g' x 1 ^ 2 ≤ b ^ 2)
    (U Z : VK.E₁) (sw : ℕ → ℝ)
    (hUZ : ‖inner ℂ Z (transOpOf (innerSet.indicator g') U)‖ ≤ sw 2 * a ∧
      ‖inner ℂ Z (transOpOf (innerSetᶜ.indicator g') U)‖ ≤ sw 8 * b)
    (hZ : ∀ x, ‖inner ℂ Z (transOpOf (innerSet.indicator g') x)‖ ≤ sw 1 * ‖x‖ / 0.186 * a ∧
      ‖inner ℂ Z (transOpOf (innerSetᶜ.indicator g') x)‖ ≤ sw 7 * ‖x‖ / 0.186 * b)
    (hU : ∀ y, ‖inner ℂ y (transOpOf (innerSet.indicator g') U)‖ ≤ sw 0 * ‖y‖ * a ∧
      ‖inner ℂ y (transOpOf (innerSetᶜ.indicator g') U)‖ ≤ sw 6 * ‖y‖ * b) :
    ∃ (f : ℂ →L[ℝ] ℂ) (h : ℂ →L[ℝ] ℂ) (P : VK.E₁ → VK.E₁ → ℂ) (Q : VK.E₁ → VK.E₁ → ℂ),
      ‖f‖ ≤ a ∧ ‖h‖ ≤ b ∧
      (∀ x y, inner ℂ y (movement (trialPencil TA (fun s => realW (g s) s))
        (trialFrozen TA (fun l z => frozenWae (g l) l z)) l x) = (LC : ℂ) * (f (P x y) + h (Q x y))) ∧
      (‖P U Z‖ ≤ sw 2 ∧ ‖Q U Z‖ ≤ sw 8) ∧
      (∀ x, ‖P x Z‖ ≤ sw 1 * ‖x‖ / 0.186 ∧ ‖Q x Z‖ ≤ sw 7 * ‖x‖ / 0.186) ∧
      (∀ y, ‖P U y‖ ≤ sw 0 * ‖y‖ ∧ ‖Q U y‖ ≤ sw 6 * ‖y‖) ∧
      (∀ x y, ‖P x y‖ ≤ 92 * ‖x‖ * ‖y‖ ∧ ‖Q x y‖ ≤ ‖x‖ * ‖y‖ / 0.186) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hg'B (0, 0) 0)
  have hS := measurableSet_innerSet
  have hmD : Measurable (innerSet.indicator g') := hg'm.indicator hS
  have hmO : Measurable (innerSetᶜ.indicator g') := hg'm.indicator hS.compl
  have ind_le : ∀ (S : Set Point) x k, |S.indicator g' x k| ≤ B := fun S x k => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hg'B x k
    · rw [Set.indicator_of_notMem hx]; simpa using hB0
  have hsplit : g' = innerSet.indicator g' + innerSetᶜ.indicator g' :=
    (Set.indicator_self_add_compl innerSet g').symm
  have hT : transOpOf g' = transOpOf (innerSet.indicator g') + transOpOf (innerSetᶜ.indicator g') := by
    conv_lhs => rw [hsplit]
    exact transOpOf_add hmD hmO (ind_le innerSet) (ind_le innerSetᶜ)
  have hmov := movement_concrete TA g hl hder hWf
  refine move_pair_scalar _ (transOpOf (innerSet.indicator g')) (transOpOf (innerSetᶜ.indicator g'))
    (fun x => ?_) U Z sw ha hb hUZ hZ hU (fun x y => ⟨?_, ?_⟩)
  · rw [hmov, hT]; rfl
  · -- inner product bound: L⁴ form
    rw [transOpOf_eq hmD (ind_le innerSet)]
    have h := Move.Sym.transOp_le_L4 (rotKappa 1) (innerSet.indicator g') hmD B (ind_le innerSet)
      (by positivity : (0 : ℝ) < 66.5 * a) hinI hin x y
    have hc := cL4_rot_le
    have hc0 := L4.cL4_nonneg (rotKappa 1)
    calc _ ≤ 66.5 * a * L4.cL4 (rotKappa 1) * ‖y‖ * ‖x‖ := h
      _ = (66.5 * L4.cL4 (rotKappa 1)) * (‖x‖ * ‖y‖ * a) := by ring
      _ ≤ 92 * (‖x‖ * ‖y‖ * a) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 92 * ‖x‖ * ‖y‖ * a := by ring
  · -- outer product bound: mass form
    rw [transOpOf_eq hmO (ind_le innerSetᶜ)]
    have hM : ∀ x, innerSetᶜ.indicator g' x 0 ^ 2 + innerSetᶜ.indicator g' x 1 ^ 2 ≤ b ^ 2 := fun x => by
      by_cases hx : x ∈ innerSetᶜ
      · rw [Set.indicator_of_mem hx]; exact hout x hx
      · rw [Set.indicator_of_notMem hx]; simp only [Pi.zero_apply]; nlinarith [sq_nonneg b]
    have h := Move.Sym.transOp_le_mass (rotKappa 1) (innerSetᶜ.indicator g') hmO B (ind_le innerSetᶜ)
      hb.le hM x y
    have hι := VK.norm_ι_le (rotKappa 1) x
    have hk := inv_sqrt_rot_le
    have hx1 : ‖VK.ι (rotKappa 1) x‖ ≤ ‖x‖ / 0.186 := by
      refine hι.trans ?_
      rw [div_eq_mul_one_div, div_eq_mul_one_div ‖x‖]
      exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)
    calc _ ≤ b * ‖y‖ * ‖VK.ι (rotKappa 1) x‖ := h
      _ ≤ b * ‖y‖ * (‖x‖ / 0.186) := mul_le_mul_of_nonneg_left hx1 (by positivity)
      _ = ‖x‖ * ‖y‖ / 0.186 * b := by ring

#print axioms cL4_rot_le
#print axioms move_pair_concrete

end Karman.Wake
