import Karman.MoveWeights
import Karman.AnnulusIneq

/-!
# Almost every point of the annulus lies, in log-polar variables, in an open cell of an inner strip

`notes/lean/moving-weights-spec.md`, design (ii). The grid lines of the trial mesh (circles r = e^{bx i}, rays
arg = ±θk c) form a null set `gridSet` of the plane (`gridSet_null`, through the polar change of variables
`Annulus.lintegral_annulus`). Off it, every x with 1 < |x| < 1600 has w = log x (or its mirror w̄) in an open cell
(bx i, bx (i+1)) × (θk c, θk (c+1)) with i an inner strip (`good_cell`).
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate
open Karman.Wake TrialStream Karman.Hermite1D

/-- The grid lines of the trial mesh in the plane. -/
def gridSet : Set Point :=
  (⋃ i ∈ Finset.range 537, radius ⁻¹' {Real.exp (bx i)}) ∪
    ⋃ c ∈ Finset.range 50, (fun x => Complex.arg (toC x)) ⁻¹' {θk c, -θk c}

lemma measurable_radius : Measurable radius := by
  unfold radius; fun_prop

lemma measurableSet_gridSet : MeasurableSet gridSet := by
  refine MeasurableSet.union (Finset.measurableSet_biUnion _ fun i _ => measurable_radius (by simp)) ?_
  refine Finset.measurableSet_biUnion _ fun c _ => ?_
  exact (Complex.measurable_arg.comp toC.continuous.measurable) (by simp [Set.Finite.measurableSet])

lemma arg_toC_pol {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) : Complex.arg (toC (Annulus.pol r θ)) = θ := by
  have e : toC (Annulus.pol r θ) = (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext
    · simp [toC_re, Annulus.pol, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    · simp [toC_im, Annulus.pol, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [e, Complex.arg_real_mul _ hr, Complex.arg_cos_add_sin_mul_I hθ]

/-- The lines of the polar rectangle that `gridSet` pulls back to. -/
def polarLines : Set (ℝ × ℝ) :=
  (⋃ i ∈ Finset.range 537, {Real.exp (bx i)} ×ˢ univ) ∪ ⋃ c ∈ Finset.range 50, univ ×ˢ {θk c, -θk c}

lemma polarLines_null : volume polarLines = 0 := by
  refine measure_union_null ?_ ?_
  · refine nonpos_iff_eq_zero.1 ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  · refine nonpos_iff_eq_zero.1 ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, (Set.toFinite ({θk c, -θk c} : Set ℝ)).measure_zero, mul_zero]

/-- **The grid lines are null in every annulus.** -/
theorem gridSet_null (R : ℝ) : volume.restrict (Annulus.annulus R) gridSet = 0 := by
  rw [← lintegral_indicator_one measurableSet_gridSet, Annulus.lintegral_annulus]
  have hL : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∉ polarLines := measure_eq_zero_iff_ae_notMem.1 polarLines_null
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_of_ae hL, ae_restrict_mem (Annulus.measurableSet_P R)] with p hp hP
  have hr : 0 < p.1 := lt_trans one_pos hP.1.1
  have hθ : p.2 ∈ Ioc (-π) π := ⟨hP.2.1, hP.2.2.le⟩
  rw [Set.indicator_of_notMem, mul_zero]
  intro hg
  apply hp
  rcases hg with hg | hg
  · simp only [mem_iUnion, mem_preimage, mem_singleton_iff, Finset.mem_range] at hg
    obtain ⟨i, hi, he⟩ := hg
    rw [Annulus.radius_pol hr.le] at he
    exact Or.inl (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ⟨he, mem_univ _⟩)
  · simp only [mem_iUnion, mem_preimage, Finset.mem_range] at hg
    obtain ⟨c, hc, he⟩ := hg
    rw [arg_toC_pol hr hθ] at he
    exact Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hc)) ⟨mem_univ _, he⟩)

lemma θk_nonneg' {j : ℕ} (hj : j ≤ 49) : 0 ≤ θk j := by
  have := t_mono θk_strict (Nat.zero_le j) hj; rwa [θk_zero] at this

lemma bx_536_ge : (8 : ℝ) ≤ bx 536 := by
  have h : bxNum.getD 536 0 = 3443854564649496576 := by decide +kernel
  rw [bx, h]; norm_num

lemma log_1600_lt : Real.log 1600 < 8 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h8]
  calc (1600 : ℝ) < 2.7182818283 ^ 8 := by norm_num
    _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h1.le 8

/-- **Off the grid lines, a point of the annulus lies in an open cell of an inner strip** (w = log x or w̄). -/
theorem good_cell {x : Point} (hx : x ∈ Annulus.annulus 1600) (hg : x ∉ gridSet) :
    ∃ i ∈ innerStrips, ∃ c < 49, Complex.log (toC x) ∈ cell i c ∨ conj (Complex.log (toC x)) ∈ cell i c := by
  set w := Complex.log (toC x) with hw
  have hrad : 0 < radius x := lt_trans one_pos hx.1
  have hre : w.re = Real.log (radius x) := by rw [hw, Complex.log_re, norm_toC]
  have hξ0 : 0 < w.re := by rw [hre]; exact Real.log_pos hx.1
  have hξ1 : w.re < Real.log 1600 := by rw [hre]; exact Real.log_lt_log hrad hx.2
  have hrad_ne : ∀ i < 537, w.re ≠ bx i := fun i hi he => by
    apply hg
    refine Or.inl (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ?_)
    show radius x = Real.exp (bx i)
    rw [← he, hre, Real.exp_log hrad]
  have hang_ne : ∀ c < 50, |w.im| ≠ θk c := fun c hc he => by
    apply hg
    refine Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hc)) ?_)
    show Complex.arg (toC x) ∈ ({θk c, -θk c} : Set ℝ)
    have him : w.im = Complex.arg (toC x) := by rw [hw, Complex.log_im]
    rw [← him]
    rcases abs_eq (θk_nonneg' (by omega : c ≤ 49)) |>.1 he with h | h
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨i, hi, hIi⟩ := exists_cell (t := bx) (n := 536) (y := w.re) (by norm_num)
    ⟨by rw [bx_zero]; exact hξ0.le, (hξ1.trans (log_1600_lt.trans_le bx_536_ge)).le⟩
  have hθ : |w.im| ∈ Icc (θk 0) (θk 49) := by
    rw [θk_zero, θk_last]
    refine ⟨abs_nonneg _, abs_le.2 ⟨?_, ?_⟩⟩
    · rw [hw, Complex.log_im]; exact (Complex.neg_pi_lt_arg _).le
    · rw [hw, Complex.log_im]; exact Complex.arg_le_pi _
  obtain ⟨c, hc, hIc⟩ := exists_cell (t := θk) (n := 49) (by norm_num) hθ
  have hIo : w.re ∈ Ioo (bx i) (bx (i + 1)) :=
    ⟨lt_of_le_of_ne hIi.1 (hrad_ne i (by omega)).symm, lt_of_le_of_ne hIi.2 (hrad_ne (i + 1) (by omega))⟩
  have hJo : |w.im| ∈ Ioo (θk c) (θk (c + 1)) :=
    ⟨lt_of_le_of_ne hIc.1 (hang_ne c (by omega)).symm, lt_of_le_of_ne hIc.2 (hang_ne (c + 1) (by omega))⟩
  refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, (hIo.1.trans hξ1).le⟩, c, hc, ?_⟩
  rcases le_or_gt 0 w.im with h0 | h0
  · left
    rw [abs_of_nonneg h0] at hJo
    exact ⟨hIo, hJo⟩
  · right
    rw [abs_of_neg h0] at hJo
    exact ⟨by simpa using hIo, by simpa using hJo⟩

#print axioms gridSet_null
#print axioms good_cell

end Karman.Wake.MoveW
