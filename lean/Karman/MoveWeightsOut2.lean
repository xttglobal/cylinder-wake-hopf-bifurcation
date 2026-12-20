import Karman.MoveWeightsOut
import Karman.MoveWeightsSw1

/-!
# The outer adjoint slots sw7 and sw8 from the certified weights W[7], W[8]

`notes/lean/moving-weights-spec.md`, "Term-by-term match", sw7 and sw8. Through the change of variables x = e^w
(`lintegral_dx_eq_halfStrip`, dx = |e^w|² dw) and the strain identity D_Z(e^w) ≤ 2^{-1/2}e^{−2ξ}Σ_j flatStrain_j(w)
(`combZ_strain_le`, valid where DΨ_j is differentiable: on the open cells, their mirrors, and beyond ξL):

* sw7: |e^w|²·2|sym∇Z₀|² ≤ ½e^{−2ξ}(Σ_j flatStrain_j)² ≤ ½e^{−2x_i}(Σ_j flatStrain_j)² on cell (i, c); Minkowski per
  cell gives ½n²; the two halves θ ≷ 0 give back 1: ∫_{r ≥ 1600} 2|sym∇Z₀|² dx ≤ Σ n² = `progW7sq`.
* sw8: |e^w|²·D_Z·|U₀| ≤ ½e^{−ξ}(Σ flatStrain)(Σ flatVel) (with `combU_flat_le`); Cauchy–Schwarz and Minkowski per
  cell give ½m·n: ∫_{r ≥ 1600} D_Z|U₀| dx ≤ Σ m·n = `progW8`.

The flat grid lines are null (`flatLines_null`); off the cover nothing is integrated (`outer_cover_bound`).
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate
open Karman.Wake TrialStream JetData Karman.Hermite1D

/-! ## The flat integrand and the outer cover, generic -/

lemma measurableSet_cell (i c : ℕ) : MeasurableSet (cell i c) := (StrainFlat.isOpen_cell i c).measurableSet

/-- The flat integrand of ∫_{r ≥ 1600} F dx: |e^w|² (1_O F)(e^w). -/
def flatOf (F : Point → ℝ) (w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Complex.normSq (Complex.exp w)) *
    innerSetᶜ.indicator (fun x => ENNReal.ofReal (F x)) (toC.symm (Complex.exp w))

lemma flatOf_le (F : Point → ℝ) (w : ℂ) :
    flatOf F w ≤ ENNReal.ofReal (Complex.normSq (Complex.exp w) * F (toC.symm (Complex.exp w))) := by
  unfold flatOf
  rw [ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
  exact mul_le_mul_left' (Set.indicator_le_self _ (fun x => ENNReal.ofReal (F x)) _) _

/-- ∫_{r ≥ 1600} F dx ≤ ∫ over {ξ ≥ log 1600} of the flat integrand. -/
lemma halfStrip_reduce (F : Point → ℝ) :
    ∫⁻ x in innerSetᶜ, ENNReal.ofReal (F x) ∂dx ≤
      ∫⁻ w in halfStrip ∩ {w : ℂ | Real.log 1600 ≤ w.re}, flatOf F w := by
  have hL : MeasurableSet {w : ℂ | Real.log 1600 ≤ w.re} := measurableSet_le measurable_const Complex.measurable_re
  rw [← lintegral_indicator measurableSet_innerSet.compl, lintegral_dx_eq_halfStrip,
    Set.inter_comm halfStrip, ← setLIntegral_indicator hL]
  refine lintegral_mono fun w => ?_
  by_cases hwL : w ∈ {w : ℂ | Real.log 1600 ≤ w.re}
  · rw [Set.indicator_of_mem hwL]; exact le_rfl
  · have hx : toC.symm (Complex.exp w) ∉ innerSetᶜ := fun h => h (by
      show radius (toC.symm (Complex.exp w)) < 1600
      rw [radius_symm_exp]
      have : w.re < Real.log 1600 := not_le.1 hwL
      calc Real.exp w.re < Real.exp (Real.log 1600) := Real.exp_lt_exp.2 this
        _ = 1600 := Real.exp_log (by norm_num))
    rw [Set.indicator_of_notMem hx, mul_zero]; exact zero_le'

/-- **Outer cover, generic.** If H is bounded on each outer cell by K i, on each mirror cell by K i ∘ conj, and
vanishes beyond ξL, then ∫ over {ξ ≥ log 1600} of H ≤ 2 Σ_i Σ_c ∫_cell K i. -/
theorem outer_cover_bound (H : ℂ → ℝ≥0∞) (K : ℕ → ℂ → ℝ≥0∞)
    (hcell : ∀ i ∈ outerStrips, ∀ c < 49, ∀ w ∈ cell i c, H w ≤ K i w)
    (hmir : ∀ i ∈ outerStrips, ∀ c < 49, ∀ w : ℂ, conj w ∈ cell i c → H w ≤ K i (conj w))
    (hfar : ∀ w : ℂ, ξL < w.re → H w = 0) :
    ∫⁻ w in halfStrip ∩ {w : ℂ | Real.log 1600 ≤ w.re}, H w ≤
      2 * ∑ i ∈ outerStrips, ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c, K i w := by
  have hcov : halfStrip ∩ {w : ℂ | Real.log 1600 ≤ w.re} ⊆
      ((outerCells ∪ (starRingEnd ℂ) ⁻¹' outerCells) ∪ flatLines) ∪ {w : ℂ | ξL < w.re} := by
    intro w ⟨hw, hL⟩
    by_cases hfr : ξL < w.re
    · exact Or.inr hfr
    left
    by_cases hn : w ∈ flatLines
    · exact Or.inr hn
    left
    exact outer_cover hL (not_lt.1 hfr) (abs_lt.2 ⟨hw.2.1, hw.2.2⟩) hn
  have hfl : ∫⁻ w in flatLines, H w = 0 := setLIntegral_measure_zero _ _ flatLines_null
  have hfar' : ∫⁻ w in {w : ℂ | ξL < w.re}, H w = 0 :=
    (setLIntegral_congr_fun (measurableSet_lt measurable_const Complex.measurable_re)
      fun w hw => hfar w hw).trans lintegral_zero
  have hS : ∫⁻ w in outerCells, H w ≤
      ∑ i ∈ outerStrips, ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c, K i w := by
    unfold outerCells
    refine (setLIntegral_biUnion_le _ _ _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    refine (setLIntegral_biUnion_le _ _ _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    exact setLIntegral_mono' (measurableSet_cell i c) (hcell i hi c (Finset.mem_range.1 hc))
  have hM : ∫⁻ w in (starRingEnd ℂ) ⁻¹' outerCells, H w ≤
      ∑ i ∈ outerStrips, ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c, K i w := by
    have e : (starRingEnd ℂ) ⁻¹' outerCells =
        ⋃ i ∈ outerStrips, ⋃ c ∈ Finset.range 49, (starRingEnd ℂ) ⁻¹' cell i c := by
      unfold outerCells; simp only [Set.preimage_iUnion]
    rw [e]
    refine (setLIntegral_biUnion_le _ _ _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    refine (setLIntegral_biUnion_le _ _ _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    have hm : MeasurableSet ((starRingEnd ℂ) ⁻¹' cell i c) :=
      Complex.continuous_conj.measurable (measurableSet_cell i c)
    calc ∫⁻ w in (starRingEnd ℂ) ⁻¹' cell i c, H w
        ≤ ∫⁻ w in (starRingEnd ℂ) ⁻¹' cell i c, K i (starRingEnd ℂ w) :=
          setLIntegral_mono' hm fun w hw => hmir i hi c (Finset.mem_range.1 hc) w hw
      _ = ∫⁻ w in cell i c, K i w :=
          conj_measurePreserving.setLIntegral_comp_preimage_emb conj_measurableEmbedding (K i) (cell i c)
  calc ∫⁻ w in halfStrip ∩ {w : ℂ | Real.log 1600 ≤ w.re}, H w
      ≤ ∫⁻ w in ((outerCells ∪ (starRingEnd ℂ) ⁻¹' outerCells) ∪ flatLines) ∪ {w : ℂ | ξL < w.re}, H w :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ w in outerCells, H w) + (∫⁻ w in (starRingEnd ℂ) ⁻¹' outerCells, H w) +
          (∫⁻ w in flatLines, H w) + (∫⁻ w in {w : ℂ | ξL < w.re}, H w) := by
        refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
        refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
        exact lintegral_union_le _ _ _
    _ ≤ _ := by
        rw [hfl, hfar', add_zero, add_zero, two_mul]; exact add_le_add hS hM

/-! ## Beyond ξL, measurability -/

lemma fderiv_trialPsi_far (x : ℕ → ℂ) {w : ℂ} (hw : ξL < w.re) :
    fderiv ℝ (trialPsi x) =ᶠ[nhds w] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with v hv
  have hev : trialPsi x =ᶠ[nhds v] fun _ => (0 : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hv] with u hu
    exact (trial_streamHyp x).far u hu.le
  rw [hev.fderiv_eq, fderiv_const_apply]

lemma differentiableAt_far (x : ℕ → ℂ) {w : ℂ} (hw : ξL < w.re) :
    DifferentiableAt ℝ (fderiv ℝ (trialPsi x)) w :=
  (differentiableAt_const _).congr_of_eventuallyEq (fderiv_trialPsi_far x hw)

lemma flatStrain_far (x : ℕ → ℂ) {w : ℂ} (hw : ξL < w.re) : flatStrain (trialPsi x) w = 0 := by
  have h1 := fderiv_trialPsi_far x hw
  have h0 : fderiv ℝ (trialPsi x) w = 0 := h1.self_of_nhds
  have hd2 : ∀ b : ℂ, (fun v => fderiv ℝ (trialPsi x) v b) =ᶠ[nhds w] fun _ => (0 : ℂ) := fun b => by
    filter_upwards [h1] with v hv
    simp only [hv, ContinuousLinearMap.zero_apply]
  have hD : ∀ a b, d2 (trialPsi x) a b w = 0 := fun a b => by
    rw [d2, (hd2 b).fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply]
  simp [flatStrain, strainE, strainG, dξ, dθ, hD, h0]

lemma measurable_d2 (Ψ : ℂ → ℂ) (a b : ℂ) : Measurable (d2 Ψ a b) := by
  unfold d2
  exact measurable_fderiv_apply_const ℝ (fun w => fderiv ℝ Ψ w b) a

lemma measurable_flatStrain (Ψ : ℂ → ℂ) : Measurable (flatStrain Ψ) := by
  have hξ : Measurable (dξ Ψ) := by unfold dξ; exact measurable_fderiv_apply_const ℝ Ψ 1
  have hθ : Measurable (dθ Ψ) := by unfold dθ; exact measurable_fderiv_apply_const ℝ Ψ Complex.I
  have hE : Measurable (strainE Ψ) := by
    unfold strainE; exact measurable_const.mul ((measurable_d2 Ψ 1 Complex.I).sub hθ)
  have hG : Measurable (strainG Ψ) := by
    unfold strainG
    exact ((measurable_d2 Ψ Complex.I Complex.I).sub (measurable_d2 Ψ 1 1)).add (measurable_const.mul hξ)
  unfold flatStrain
  exact ((hE.norm.pow_const 2).add (hG.norm.pow_const 2)).sqrt

lemma normSq_exp' (w : ℂ) : Complex.normSq (Complex.exp w) = Real.exp w.re ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]

lemma exp_neg_two_mul' (x : ℝ) : Real.exp (-2 * x) = (Real.exp x)⁻¹ ^ 2 := by
  rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-! ## sw7: ∫_{r ≥ 1600} 2|sym∇Z₀|² dx ≤ Σ n² -/

/-- The integrand of sw7, 2Σ|sym∇Z₀|². -/
def F7 (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ) : Point → ℝ :=
  fun x => 2 * ∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val x i k‖ ^ 2

lemma real_sw7 {E Q T : ℝ} (hE : 0 < E) (hQ : 0 ≤ Q)
    (h : Real.sqrt Q ≤ (Real.sqrt 2)⁻¹ * (E⁻¹) ^ 2 * T) :
    E ^ 2 * Q ≤ (1 / 2) * (E⁻¹) ^ 2 * T ^ 2 := by
  have hr : 0 ≤ (Real.sqrt 2)⁻¹ * (E⁻¹) ^ 2 * T := (Real.sqrt_nonneg _).trans h
  have h2 : Q ≤ ((Real.sqrt 2)⁻¹ * (E⁻¹) ^ 2 * T) ^ 2 := by
    rw [← Real.sq_sqrt hQ]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have e2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hE' : E ^ 2 * (E⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hE.ne', one_pow]
  calc E ^ 2 * Q ≤ E ^ 2 * ((Real.sqrt 2)⁻¹ * (E⁻¹) ^ 2 * T) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (E ^ 2 * (E⁻¹) ^ 2) * ((Real.sqrt 2)⁻¹) ^ 2 * (E⁻¹) ^ 2 * T ^ 2 := by ring
    _ = _ := by rw [hE', e2]; ring

/-- The flat density of 2|sym∇Z₀|² where the order streams are twice differentiable. -/
lemma combZ_flat_le (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1) {w : ℂ}
    (hd : ∀ j : Fin 6, DifferentiableAt ℝ (fderiv ℝ (psi A 1 j)) w) :
    Complex.normSq (Complex.exp w) * F7 A s t (toC.symm (Complex.exp w)) ≤
      (1 / 2) * Real.exp (-2 * w.re) * (∑ j : Fin 6, flatStrain (psi A 1 j) w) ^ 2 := by
  have h := combZ_strain_le A s t ha (toC.apply_symm_apply (Complex.exp w)).symm hd
  rw [exp_neg_two_mul'] at h ⊢
  rw [normSq_exp']
  exact real_sw7 (Real.exp_pos _) (by unfold F7; positivity) h

lemma flatOf_F7_le (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1) {w : ℂ}
    (hd : ∀ j : Fin 6, DifferentiableAt ℝ (fderiv ℝ (psi A 1 j)) w) :
    flatOf (F7 A s t) w ≤
      ENNReal.ofReal ((1 / 2) * Real.exp (-2 * w.re) * (∑ j : Fin 6, flatStrain (psi A 1 j) w) ^ 2) :=
  (flatOf_le _ w).trans (ENNReal.ofReal_le_ofReal (combZ_flat_le A s t ha hd))

/-- Twice differentiability of the order streams on a cell or its mirror. -/
lemma hd_cell (A : TrialData.TrialArchive) (k : Fin 2) {i c : ℕ} (hi : i < 536) (hc : c < 49) {w : ℂ}
    (hw : w ∈ cell i c ∨ conj w ∈ cell i c) :
    ∀ j : Fin 6, DifferentiableAt ℝ (fderiv ℝ (psi A k j)) w := fun j => by
  rcases hw with h | h
  · exact StrainFlat.differentiableAt_fderiv_trialPsi _ hi hc h
  · have := StrainFlat.differentiableAt_fderiv_trialPsi_conj (A.coeff k j) hi hc h
    rwa [Complex.conj_conj] at this

lemma re_cell {i c : ℕ} {w : ℂ} (hw : w ∈ cell i c ∨ conj w ∈ cell i c) : bx i < w.re := by
  rcases hw with h | h
  · exact h.1.1
  · simpa using h.1.1

lemma flatOf_F7_cell (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1) {i c : ℕ} (hi : i < 536) (hc : c < 49)
    {w : ℂ} (hw : w ∈ cell i c ∨ conj w ∈ cell i c) :
    flatOf (F7 A s t) w ≤
      ENNReal.ofReal ((1 / 2) * Real.exp (-2 * bx i) * (∑ j : Fin 6, flatStrain (psi A 1 j) w) ^ 2) := by
  refine (flatOf_F7_le A s t ha (hd_cell A 1 hi hc hw)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hre := re_cell hw
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)) (sq_nonneg _)

lemma flatOf_F7_far (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1) {w : ℂ} (hw : ξL < w.re) :
    flatOf (F7 A s t) w = 0 := by
  refine le_antisymm ((flatOf_F7_le A s t ha fun j => differentiableAt_far _ hw).trans (le_of_eq ?_)) bot_le
  simp only [psi, flatStrain_far _ hw, Finset.sum_const_zero]; simp

/-- **Per cell**: ∫_cell ½e^{−2x_i}(Σ_j flatStrain_j)² ≤ ½ n². -/
lemma cell_strain_sq_le (A : TrialData.TrialArchive) (i c : ℕ) :
    ∫⁻ w in cell i c, ENNReal.ofReal ((1 / 2) * Real.exp (-2 * bx i) *
        (∑ j : Fin 6, flatStrain (psi A 1 j) w) ^ 2) ≤ ENNReal.ofReal (1 / 2) * nC A i c ^ 2 := by
  have he : Real.exp (-2 * bx i) = Real.exp (-bx i) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hpt : ∀ w, ENNReal.ofReal ((1 / 2) * Real.exp (-2 * bx i) * (∑ j : Fin 6, flatStrain (psi A 1 j) w) ^ 2) =
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (Real.exp (-bx i)) ^ 2 *
        (∑ j : Fin 6, ENNReal.ofReal (flatStrain (psi A 1 j) w)) ^ (2 : ℝ)) := fun w => by
    rw [he, ENNReal.ofReal_mul (p := (1 / 2 : ℝ) * Real.exp (-bx i) ^ 2) (by positivity),
      ENNReal.ofReal_mul (p := (1 / 2 : ℝ)) (by norm_num), mul_assoc,
      ENNReal.ofReal_pow (Real.exp_pos _).le,
      ENNReal.ofReal_pow (p := ∑ j : Fin 6, flatStrain (psi A 1 j) w)
        (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun j : Fin 6 => flatStrain (psi A 1 j) w)
        (fun j _ => Real.sqrt_nonneg _), ENNReal.rpow_two]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_left' ?_ _
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), nC, mul_pow]
  refine mul_le_mul_left' ?_ _
  have hM := lintegral_sum_sq_le (volume.restrict (cell i c)) Finset.univ
    (fun j : Fin 6 => fun w => ENNReal.ofReal (flatStrain (psi A 1 j) w))
    (fun j => (measurable_flatStrain _).ennreal_ofReal.aemeasurable)
  have h2 := ENNReal.rpow_le_rpow hM (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two] at h2
  refine h2.trans (le_of_eq ?_)
  simp only [cellMass, ENNReal.rpow_two]

/-- **∫_{r ≥ 1600} 2|sym∇Z₀|² dx ≤ W[7]²** (as `progW7sq`, ℝ≥0∞). -/
theorem outer_strain_le (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1) :
    ∫⁻ x in innerSetᶜ, ENNReal.ofReal (F7 A s t x) ∂dx ≤ progW7sq A := by
  refine (halfStrip_reduce _).trans ?_
  refine (outer_cover_bound _ (fun i w => ENNReal.ofReal ((1 / 2) * Real.exp (-2 * bx i) *
      (∑ j : Fin 6, flatStrain (psi A 1 j) w) ^ 2)) ?_ ?_ ?_).trans ?_
  · intro i hi c hc w hw
    exact flatOf_F7_cell A s t ha (Finset.mem_range.1 (Finset.mem_filter.1 hi).1) hc (Or.inl hw)
  · intro i hi c hc w hw
    have := flatOf_F7_cell A s t ha (Finset.mem_range.1 (Finset.mem_filter.1 hi).1) hc (Or.inr hw)
    simpa only [psi, StrainFlat.trial_flatStrain_conj] using this
  · intro w hw
    exact flatOf_F7_far A s t ha hw
  · calc 2 * ∑ i ∈ outerStrips, ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c,
          ENNReal.ofReal ((1 / 2) * Real.exp (-2 * bx i) * (∑ j : Fin 6, flatStrain (psi A 1 j) w) ^ 2)
        ≤ 2 * (ENNReal.ofReal (1 / 2) * progW7sq A) := by
          refine mul_le_mul_left' ?_ 2
          rw [progW7sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun c _ => cell_strain_sq_le A i c
      _ = progW7sq A := by
          rw [two_mul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- **Slot sw7 from the certified weight.** -/
theorem slot_sw7 (A : TrialData.TrialArchive) (hW : progW7sq A ≤ ENNReal.ofReal (stored 7) ^ 2)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (φ : Point → Idx → ℝ) (hm : Measurable φ) {B : ℝ} (hB : ∀ x k, |φ x k| ≤ B) {b : ℝ}
    (hout : ∀ x, x ∉ innerSet → φ x 0 ^ 2 + φ x 1 ^ 2 ≤ b ^ 2) (x : VK.E₁) :
    ‖inner ℂ (VK.trialZ (trialV A) s t) (transOpOf (innerSetᶜ.indicator φ) x)‖ ≤
      chainSw 7 * ‖x‖ / 0.186 * |b| := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0) 0)
  have hS := measurableSet_innerSet.compl
  have hmO : Measurable (innerSetᶜ.indicator φ) := hm.indicator hS
  have ind_le : ∀ x k, |innerSetᶜ.indicator φ x k| ≤ B := fun x k => by
    by_cases hx : x ∈ innerSetᶜ
    · rw [Set.indicator_of_mem hx]; exact hB x k
    · rw [Set.indicator_of_notMem hx]; simpa using hB0
  have hf0 : ∀ x, 0 ≤ F7 A s t x := fun x => by unfold F7; positivity
  have hfm : Measurable (F7 A s t) := by
    unfold F7
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (Move.Sym.measurable_symD _ i k).norm.pow_const 2)
  have hlin := outer_strain_le A s t ha
  have hfin : ∫⁻ x in innerSetᶜ, ENNReal.ofReal (F7 A s t x) ∂dx < ⊤ :=
    lt_of_le_of_lt (hlin.trans hW) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hvi : IntegrableOn (F7 A s t) innerSetᶜ dx :=
    ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)).2 hfin⟩
  rw [transOpOf_eq hmO ind_le, trialZ_comb A s t]
  refine (Move.Sym.sw7_route (rotKappa 1) φ hmO B ind_le (combZ A s t) hout hvi x).trans ?_
  have hS7 : 0 ≤ stored 7 := by rw [stored_7]; norm_num
  have hint : ∫ x in innerSetᶜ, F7 A s t x ∂dx ≤ stored 7 ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hfm.aestronglyMeasurable]
    have := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hlin.trans hW)
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hS7] at this
  have hsq : Real.sqrt (∫ x in innerSetᶜ, F7 A s t x ∂dx) ≤ chainSw 7 := by
    refine (Real.sqrt_le_sqrt hint).trans ?_
    rw [Real.sqrt_sq hS7]; exact stored_le_weight 7 hS7
  have hc7 : 0 ≤ chainSw 7 := hS7.trans (stored_le_weight 7 hS7)
  have hx1 : ‖VK.ι (rotKappa 1) x‖ ≤ ‖x‖ / 0.186 := by
    refine (VK.norm_ι_le (rotKappa 1) x).trans ?_
    rw [div_eq_mul_one_div, div_eq_mul_one_div ‖x‖]
    exact mul_le_mul_of_nonneg_left inv_sqrt_rot_le' (norm_nonneg _)
  calc |b| * Real.sqrt (∫ x in innerSetᶜ, F7 A s t x ∂dx) * ‖VK.ι (rotKappa 1) x‖
      ≤ |b| * chainSw 7 * (‖x‖ / 0.186) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)) hx1 (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) hc7)
    _ = chainSw 7 * ‖x‖ / 0.186 * |b| := by ring

#print axioms slot_sw7

/-! ## sw8: ∫_{r ≥ 1600} D_Z |U₀| dx ≤ Σ m·n -/

/-- The integrand of sw8, √2|sym∇Z₀|·|U₀|. -/
def F8 (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ) : Point → ℝ :=
  fun x => (Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val x i k‖ ^ 2)) *
    Real.sqrt (‖(combU A s t').val x 0‖ ^ 2 + ‖(combU A s t').val x 1‖ ^ 2)

lemma real_sw8 {E D N T V : ℝ} (hE : 0 < E) (hD0 : 0 ≤ D) (hN0 : 0 ≤ N) (hV0 : 0 ≤ V)
    (hD : D ≤ (Real.sqrt 2)⁻¹ * (E⁻¹) ^ 2 * T) (hU : E ^ 2 * N ≤ 1 / 2 * V ^ 2) :
    E ^ 2 * (D * Real.sqrt N) ≤ (1 / 2) * E⁻¹ * (T * V) := by
  have hU' : E * Real.sqrt N ≤ (Real.sqrt 2)⁻¹ * V := by
    have h2 : (E * Real.sqrt N) ^ 2 ≤ ((Real.sqrt 2)⁻¹ * V) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hN0, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
  have hr : 0 ≤ (Real.sqrt 2)⁻¹ * (E⁻¹) ^ 2 * T := hD0.trans hD
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  calc E ^ 2 * (D * Real.sqrt N) = (E * D) * (E * Real.sqrt N) := by ring
    _ ≤ (E * ((Real.sqrt 2)⁻¹ * (E⁻¹) ^ 2 * T)) * ((Real.sqrt 2)⁻¹ * V) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hD hE.le) hU' (by positivity) (by positivity)
    _ = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (E * E⁻¹) * E⁻¹ * (T * V) := by ring
    _ = _ := by rw [h2, mul_inv_cancel₀ hE.ne']; ring

/-- The flat density of D_Z |U₀| where the adjoint order streams are twice differentiable. -/
lemma combZU_flat_le (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (ha' : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1) {w : ℂ}
    (hd : ∀ j : Fin 6, DifferentiableAt ℝ (fderiv ℝ (psi A 1 j)) w) :
    Complex.normSq (Complex.exp w) * F8 A s t t' (toC.symm (Complex.exp w)) ≤
      (1 / 2) * Real.exp (-w.re) *
        ((∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w) := by
  have hZ := combZ_strain_le A s t ha (toC.apply_symm_apply (Complex.exp w)).symm hd
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), exp_neg_two_mul'] at hZ
  have hU := combU_flat_le A s t' ha' w
  rw [normSq_exp'] at hU
  rw [normSq_exp', Real.exp_neg]
  exact real_sw8 (Real.exp_pos _) (by positivity) (by positivity)
    (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _) hZ hU

lemma flatOf_F8_le (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (ha' : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1) {w : ℂ}
    (hd : ∀ j : Fin 6, DifferentiableAt ℝ (fderiv ℝ (psi A 1 j)) w) :
    flatOf (F8 A s t t') w ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-w.re) *
      ((∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w)) :=
  (flatOf_le _ w).trans (ENNReal.ofReal_le_ofReal (combZU_flat_le A s t t' ha ha' hd))

lemma flatOf_F8_cell (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (ha' : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1) {i c : ℕ} (hi : i < 536) (hc : c < 49)
    {w : ℂ} (hw : w ∈ cell i c ∨ conj w ∈ cell i c) :
    flatOf (F8 A s t t') w ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-bx i) *
      ((∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w)) := by
  refine (flatOf_F8_le A s t t' ha ha' (hd_cell A 1 hi hc hw)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hre := re_cell hw
  have hTV : 0 ≤ (∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w :=
    mul_nonneg (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)) hTV

lemma flatOf_F8_far (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (ha' : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1) {w : ℂ} (hw : ξL < w.re) :
    flatOf (F8 A s t t') w = 0 := by
  refine le_antisymm ((flatOf_F8_le A s t t' ha ha' fun j => differentiableAt_far _ hw).trans
    (le_of_eq ?_)) bot_le
  simp only [psi, flatStrain_far _ hw, Finset.sum_const_zero]; simp

/-- **Per cell**: ∫_cell ½e^{−x_i}(Σ flatStrain)(Σ flatVel) ≤ ½ m·n (Cauchy–Schwarz, then Minkowski per factor). -/
lemma cell_both_le (A : TrialData.TrialArchive) (i c : ℕ) :
    ∫⁻ w in cell i c, ENNReal.ofReal ((1 / 2) * Real.exp (-bx i) *
        ((∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w)) ≤
      ENNReal.ofReal (1 / 2) * (mC A i c * nC A i c) := by
  have hpt : ∀ w, ENNReal.ofReal ((1 / 2) * Real.exp (-bx i) *
        ((∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w)) =
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (Real.exp (-bx i)) *
        ((∑ j : Fin 6, ENNReal.ofReal (flatStrain (psi A 1 j) w)) *
          ∑ j : Fin 6, ENNReal.ofReal (flatVel (psi A 0 j) w))) := fun w => by
    rw [ENNReal.ofReal_mul (p := (1 / 2 : ℝ) * Real.exp (-bx i)) (by positivity),
      ENNReal.ofReal_mul (p := (1 / 2 : ℝ)) (by norm_num), mul_assoc,
      ENNReal.ofReal_mul (p := ∑ j : Fin 6, flatStrain (psi A 1 j) w)
        (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun j : Fin 6 => flatStrain (psi A 1 j) w)
        (fun j _ => Real.sqrt_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun j : Fin 6 => flatVel (psi A 0 j) w)
        (fun j _ => Real.sqrt_nonneg _)]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_left' ?_ _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have e : mC A i c * nC A i c = ENNReal.ofReal (Real.exp (-bx i)) *
      ((∑ j : Fin 6, cellMass (flatStrain (psi A 1 j)) i c) * ∑ j : Fin 6, cellMass (flatVel (psi A 0 j)) i c) := by
    rw [nC, mC]; ring
  rw [e]
  refine mul_le_mul_left' ?_ _
  have hfS : AEMeasurable (fun w => ∑ j : Fin 6, ENNReal.ofReal (flatStrain (psi A 1 j) w))
      (volume.restrict (cell i c)) :=
    (Finset.measurable_sum _ fun j _ => (measurable_flatStrain _).ennreal_ofReal).aemeasurable
  have hfV : AEMeasurable (fun w => ∑ j : Fin 6, ENNReal.ofReal (flatVel (psi A 0 j) w))
      (volume.restrict (cell i c)) :=
    (Finset.measurable_sum _ fun j _ => (measurable_flatVel _).ennreal_ofReal).aemeasurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (cell i c)) Real.HolderConjugate.two_two hfS hfV
  have hMS := lintegral_sum_sq_le (volume.restrict (cell i c)) Finset.univ
    (fun j : Fin 6 => fun w => ENNReal.ofReal (flatStrain (psi A 1 j) w))
    (fun j => (measurable_flatStrain _).ennreal_ofReal.aemeasurable)
  have hMV := lintegral_sum_sq_le (volume.restrict (cell i c)) Finset.univ
    (fun j : Fin 6 => fun w => ENNReal.ofReal (flatVel (psi A 0 j) w))
    (fun j => (measurable_flatVel _).ennreal_ofReal.aemeasurable)
  refine hH.trans (mul_le_mul' (hMS.trans (le_of_eq ?_)) (hMV.trans (le_of_eq ?_)))
  · simp only [cellMass, ENNReal.rpow_two]
  · simp only [cellMass, ENNReal.rpow_two]

/-- **∫_{r ≥ 1600} D_Z |U₀| dx ≤ W[8]** (as `progW8`, ℝ≥0∞). -/
theorem outer_both_le (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (ha' : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1) :
    ∫⁻ x in innerSetᶜ, ENNReal.ofReal (F8 A s t t' x) ∂dx ≤ progW8 A := by
  refine (halfStrip_reduce _).trans ?_
  refine (outer_cover_bound _ (fun i w => ENNReal.ofReal ((1 / 2) * Real.exp (-bx i) *
      ((∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w))) ?_ ?_ ?_).trans ?_
  · intro i hi c hc w hw
    exact flatOf_F8_cell A s t t' ha ha' (Finset.mem_range.1 (Finset.mem_filter.1 hi).1) hc (Or.inl hw)
  · intro i hi c hc w hw
    have := flatOf_F8_cell A s t t' ha ha' (Finset.mem_range.1 (Finset.mem_filter.1 hi).1) hc (Or.inr hw)
    simpa only [psi, StrainFlat.trial_flatStrain_conj, StrainFlat.trial_flatVel_conj] using this
  · intro w hw
    exact flatOf_F8_far A s t t' ha ha' hw
  · calc 2 * ∑ i ∈ outerStrips, ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c,
          ENNReal.ofReal ((1 / 2) * Real.exp (-bx i) *
            ((∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w))
        ≤ 2 * (ENNReal.ofReal (1 / 2) * progW8 A) := by
          refine mul_le_mul_left' ?_ 2
          rw [progW8, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun c _ => cell_both_le A i c
      _ = progW8 A := by
          rw [two_mul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- **Slot sw8 from the certified weight.** -/
theorem slot_sw8 (A : TrialData.TrialArchive) (hW : progW8 A ≤ ENNReal.ofReal (stored 8))
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (s : ℂ) (t t' : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (ha' : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1)
    (φ : Point → Idx → ℝ) (hm : Measurable φ) {B : ℝ} (hB : ∀ x k, |φ x k| ≤ B) {b : ℝ}
    (hout : ∀ x, x ∉ innerSet → φ x 0 ^ 2 + φ x 1 ^ 2 ≤ b ^ 2) :
    ‖inner ℂ (VK.trialZ (trialV A) s t) (transOpOf (innerSetᶜ.indicator φ) (VK.trialU (trialV A) s t'))‖ ≤
      chainSw 8 * |b| := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0) 0)
  have hS := measurableSet_innerSet.compl
  have hmO : Measurable (innerSetᶜ.indicator φ) := hm.indicator hS
  have ind_le : ∀ x k, |innerSetᶜ.indicator φ x k| ≤ B := fun x k => by
    by_cases hx : x ∈ innerSetᶜ
    · rw [Set.indicator_of_mem hx]; exact hB x k
    · rw [Set.indicator_of_notMem hx]; simpa using hB0
  have hg0 : ∀ x, 0 ≤ F8 A s t t' x := fun x => by unfold F8; positivity
  have hvc : Continuous (combU A s t').val := (combU A s t').lip.continuous
  have hgm : Measurable (F8 A s t t') := by
    unfold F8
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (Move.Sym.measurable_symD _ i k).norm.pow_const 2).sqrt).mul ?_
    exact ((((continuous_apply 0).comp hvc).norm.pow 2).add
      (((continuous_apply 1).comp hvc).norm.pow 2)).sqrt.measurable
  rw [transOpOf_eq hmO ind_le, trialZ_comb A s t, trialU_comb A s t']
  refine (Move.Sym.sw8_route (rotKappa 1) φ hmO B ind_le (combZ A s t) (combU A s t') hout).trans ?_
  have hS8 : 0 ≤ stored 8 := by rw [stored_8]; norm_num
  have hint : ∫ x in innerSetᶜ, F8 A s t t' x ∂dx ≤ stored 8 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0) hgm.aestronglyMeasurable]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((outer_both_le A s t t' ha ha').trans hW)
    rwa [ENNReal.toReal_ofReal hS8] at this
  have hc : ∫ x in innerSetᶜ, F8 A s t t' x ∂dx ≤ chainSw 8 := hint.trans (stored_le_weight 8 hS8)
  calc |b| * ∫ x in innerSetᶜ, F8 A s t t' x ∂dx ≤ |b| * chainSw 8 :=
        mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ = chainSw 8 * |b| := mul_comm _ _

#print axioms slot_sw8
#print axioms outer_strain_le
#print axioms outer_both_le

end Karman.Wake.MoveW
