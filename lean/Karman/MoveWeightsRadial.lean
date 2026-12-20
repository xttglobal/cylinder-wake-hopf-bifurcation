import Karman.MoveWeights

/-!
# The radial step majorant and ∫_1^{1600} r log r F² ≤ Σ c_i M_i²

`notes/lean/moving-weights-spec.md`, "Term-by-term match", slots sw0/sw1. With F(r) = 2^{-1/2} r⁻¹ M_i on
[e^{bx i}, e^{bx (i+1)}) (i an inner strip), ∫_1^{1600} r log r F² = Σ_i ½M_i² ∫ log r / r over the strip's part
of (1, 1600) ≤ Σ_i ½M_i² (y² − x²)/2 ≤ Σ_i c_i M_i², c_i = (y − x)y/2 (`radial_bound`).
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real
open Karman.Wake TrialStream Karman.Hermite1D

/-- The radial interval of strip i. -/
def rStrip (i : ℕ) : Set ℝ := Ico (Real.exp (bx i)) (Real.exp (bx (i + 1)))

/-- The step majorant 2^{-1/2} r⁻¹ Σ_{i ∈ s} 1_{strip i}(r) M_i. -/
def stepF (s : Finset ℕ) (M : ℕ → ℝ) (r : ℝ) : ℝ :=
  (Real.sqrt 2)⁻¹ * r⁻¹ * ∑ i ∈ s, (rStrip i).indicator (fun _ => M i) r

lemma rStrip_disjoint {i j : ℕ} (hi : i < 536) (hj : j < 536) (hij : i ≠ j) {r : ℝ}
    (hri : r ∈ rStrip i) (hrj : r ∈ rStrip j) : False := by
  rcases lt_or_gt_of_ne hij with h | h
  · have := t_mono bx_strict (show i + 1 ≤ j by omega) hj.le
    have h1 := hri.2; have h2 := hrj.1
    have := Real.exp_le_exp.2 this
    linarith
  · have := t_mono bx_strict (show j + 1 ≤ i by omega) hi.le
    have h1 := hrj.2; have h2 := hri.1
    have := Real.exp_le_exp.2 this
    linarith

lemma sq_sum_single {s : Finset ℕ} (f : ℕ → ℝ) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  rw [pow_two, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i (fun j hj hji => h i hi j hj (Ne.symm hji)) (fun h' => absurd hi h')]; ring

/-- ∫_{[a,b]} log r / r = ((log b)² − (log a)²)/2 for 0 < a ≤ b. -/
lemma integral_log_div (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Icc a b, Real.log r / r = (Real.log b ^ 2 - Real.log a ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hpos : ∀ x ∈ uIcc a b, 0 < x := fun x hx => by
    rw [uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun r => Real.log r ^ 2 / 2) (Real.log x / x) x := fun x hx => by
    have h1 := Real.hasDerivAt_log (hpos x hx).ne'
    have h2 := (h1.mul h1).div_const 2
    have e : (fun r => Real.log r ^ 2 / 2) = fun y => Real.log y * Real.log y / 2 := by funext y; ring
    rw [e]; exact h2.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · refine ContinuousOn.intervalIntegrable fun x hx => ?_
    exact ((Real.continuousAt_log (hpos x hx).ne').div continuousAt_id (hpos x hx).ne').continuousWithinAt

/-- **The radial bound.** For s ⊆ inner strips and M ≥ 0: the step majorant is square-integrable against
r log r on (1, 1600), with ∫ ≤ Σ_{i ∈ s} c_i M_i². -/
theorem radial_bound (s : Finset ℕ) (hs : s ⊆ Finset.range 536) (M : ℕ → ℝ) (hM : ∀ i, 0 ≤ M i) :
    IntegrableOn (fun r => r * Real.log r * stepF s M r ^ 2) (Ioo 1 1600) ∧
      ∫ r in Ioo 1 1600, r * Real.log r * stepF s M r ^ 2 ≤ ∑ i ∈ s, stripC i * M i ^ 2 := by
  set g : ℕ → ℝ → ℝ := fun i => (rStrip i).indicator (fun r => (1 / 2) * (Real.log r / r) * M i ^ 2)
  have hpt : ∀ r ∈ Ioo (1 : ℝ) 1600, r * Real.log r * stepF s M r ^ 2 = ∑ i ∈ s, g i r := fun r hr => by
    have hr0 : 0 < r := lt_trans one_pos hr.1
    have hsq : (∑ i ∈ s, (rStrip i).indicator (fun _ => M i) r) ^ 2 =
        ∑ i ∈ s, ((rStrip i).indicator (fun _ => M i) r) ^ 2 := by
      refine sq_sum_single _ fun i hi j hj hij => ?_
      by_cases hri : r ∈ rStrip i
      · by_cases hrj : r ∈ rStrip j
        · exact (rStrip_disjoint (Finset.mem_range.1 (hs hi)) (Finset.mem_range.1 (hs hj)) hij hri hrj).elim
        · rw [Set.indicator_of_notMem hrj, mul_zero]
      · rw [Set.indicator_of_notMem hri, zero_mul]
    rw [stepF, mul_pow, mul_pow, hsq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hri : r ∈ rStrip i
    · simp only [g, Set.indicator_of_mem hri]
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    · simp only [g, Set.indicator_of_notMem hri]; ring
  have hgm : ∀ i, Measurable (g i) := fun i =>
    ((measurable_const.mul (Real.measurable_log.div measurable_id)).mul measurable_const).indicator
      measurableSet_Ico
  have hgb : ∀ i, ∀ r ∈ Ioo (1 : ℝ) 1600, ‖g i r‖ ≤ (1 / 2) * M i ^ 2 := fun i r hr => by
    have hr0 : 0 < r := lt_trans one_pos hr.1
    have hl0 : 0 ≤ Real.log r := Real.log_nonneg hr.1.le
    have hl1 : Real.log r / r ≤ 1 := by
      rw [div_le_one hr0]; exact (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
    by_cases hri : r ∈ rStrip i
    · simp only [g, Set.indicator_of_mem hri]
      rw [Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_right hl1 (sq_nonneg (M i))
      nlinarith [sq_nonneg (M i)]
    · simp only [g, Set.indicator_of_notMem hri, norm_zero]; positivity
  have hgi : ∀ i, IntegrableOn (g i) (Ioo 1 1600) := fun i =>
    Measure.integrableOn_of_bounded (M := (1 / 2) * M i ^ 2) (by simp [Real.volume_Ioo])
      (hgm i).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall (hgb i)))
  have hsum : IntegrableOn (fun r => ∑ i ∈ s, g i r) (Ioo 1 1600) := integrable_finsetSum _ fun i _ => hgi i
  have hcongr : EqOn (fun r => r * Real.log r * stepF s M r ^ 2) (fun r => ∑ i ∈ s, g i r) (Ioo 1 1600) :=
    fun r hr => hpt r hr
  refine ⟨hsum.congr_fun hcongr.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_finsetSum _ fun i _ => hgi i]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i < 536 := Finset.mem_range.1 (hs hi)
  have hx0 : 0 ≤ bx i := by have := t_mono bx_strict (Nat.zero_le i) hi'.le; rwa [bx_zero] at this
  have hxy : bx i < bx (i + 1) := bx_strict i hi'
  set a := Real.exp (bx i); set b := Real.exp (bx (i + 1))
  have ha1 : 1 ≤ a := Real.one_le_exp hx0
  have hab : a ≤ b := Real.exp_le_exp.2 hxy.le
  -- the strip's part of (1, 1600) lies in [a, b], where the integrand is nonnegative
  have hstep : ∫ r in Ioo 1 1600, g i r = ∫ r in Ioo 1 1600 ∩ rStrip i,
      (1 / 2) * (Real.log r / r) * M i ^ 2 :=
    setIntegral_indicator measurableSet_Ico
  have hmono : ∫ r in Ioo 1 1600 ∩ rStrip i, (1 / 2) * (Real.log r / r) * M i ^ 2 ≤
      ∫ r in Icc a b, (1 / 2) * (Real.log r / r) * M i ^ 2 := by
    refine setIntegral_mono_set ?_ ?_ ?_
    · refine (ContinuousOn.integrableOn_Icc fun x hx => ?_)
      have hx0 : 0 < x := lt_of_lt_of_le one_pos (ha1.trans hx.1)
      exact ((continuousAt_const.mul ((Real.continuousAt_log hx0.ne').div continuousAt_id hx0.ne')).mul
        continuousAt_const).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
      have hx1 : 1 ≤ x := ha1.trans hx.1
      have := Real.log_nonneg hx1
      positivity
    · exact Filter.Eventually.of_forall fun x hx => ⟨hx.2.1, hx.2.2.le⟩
  have hval : ∫ r in Icc a b, (1 / 2) * (Real.log r / r) * M i ^ 2 =
      (1 / 2) * M i ^ 2 * ((bx (i + 1) ^ 2 - bx i ^ 2) / 2) := by
    have h := integral_log_div a b (lt_of_lt_of_le one_pos ha1) hab
    rw [Real.log_exp, Real.log_exp] at h
    rw [← h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    ring
  rw [hstep]
  refine hmono.trans (le_of_eq_of_le hval ?_)
  rw [stripC]
  have : (bx (i + 1) ^ 2 - bx i ^ 2) / 2 ≤ (bx (i + 1) - bx i) * bx (i + 1) := by nlinarith
  have hM2 := sq_nonneg (M i)
  nlinarith

#print axioms radial_bound

end Karman.Wake.MoveW
