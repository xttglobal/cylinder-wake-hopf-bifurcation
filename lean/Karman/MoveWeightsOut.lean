import Karman.MoveWeightsSw0

/-!
# The outer slots: ∫_{r ≥ 1600} |U₀|² dx through the flat strip

`notes/lean/moving-weights-spec.md`, "Term-by-term match", sw6. The change of variables x = e^w (dx = |e^w|² dw,
`lintegral_dx_eq_halfStrip`) and the velocity identity |e^w|²|U₀(e^w)|² = ½(|Σ a Ψ_ξ|² + |Σ a Ψ_θ|²)(w)
(`vel_comb`) turn ∫_{r ≥ 1600} |U₀|² dx into ½∫ over the flat half strip {ξ ≥ log 1600, |θ| < π}; the streams are
even in θ, so this is ∫ over θ ∈ (0, π), which the open cells of the outer strips cover a.e.
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate
open Karman.Wake TrialStream JetData Karman.Hermite1D

/-- **Change of variables, ℝ≥0∞ form.** ∫⁻_Ω F = ∫⁻_{halfStrip} |e^w|² F(e^w). -/
theorem lintegral_dx_eq_halfStrip (F : Point → ℝ≥0∞) :
    ∫⁻ x, F x ∂dx = ∫⁻ w in halfStrip,
      ENNReal.ofReal (Complex.normSq (Complex.exp w)) * F (toC.symm (Complex.exp w)) := by
  have he : ∀ p : Point, Complex.measurableEquivRealProd.symm p = toC p := fun p => by
    apply Complex.ext <;> simp [toC_re, toC_im, Complex.measurableEquivRealProd_symm_apply]
  have hset : Complex.measurableEquivRealProd.symm ⁻¹' ({z : ℂ | 1 < ‖z‖} ∩ Complex.slitPlane) =
      Ω ∩ polarCoord.source := by
    ext p
    simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, he, norm_toC, Complex.mem_slitPlane_iff,
      polarCoord_source, mem_union, toC_re, toC_im]
    rfl
  have hΩ : (Ω : Set Point) =ᵐ[volume]
      Complex.measurableEquivRealProd.symm ⁻¹' ({z : ℂ | 1 < ‖z‖} ∩ Complex.slitPlane) := by
    rw [hset]
    have := (Filter.EventuallyEq.refl (ae volume) (Ω : Set Point)).inter polarCoord_source_ae_eq_univ
    rw [inter_univ] at this
    exact this.symm
  calc ∫⁻ x, F x ∂dx = ∫⁻ x in Ω, F x := rfl
    _ = ∫⁻ x in Complex.measurableEquivRealProd.symm ⁻¹' ({z : ℂ | 1 < ‖z‖} ∩ Complex.slitPlane),
          F (toC.symm (Complex.measurableEquivRealProd.symm x)) := by
        rw [setLIntegral_congr hΩ]
        simp only [he, ContinuousLinearEquiv.symm_apply_apply]
    _ = ∫⁻ z in {z : ℂ | 1 < ‖z‖} ∩ Complex.slitPlane, F (toC.symm z) :=
        (Complex.volume_preserving_equiv_real_prod.symm).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.measurableEmbedding _) (fun z => F (toC.symm z)) _
    _ = ∫⁻ z in Complex.exp '' halfStrip, F (toC.symm z) := by rw [exp_image_halfStrip]
    _ = ∫⁻ w in halfStrip, ENNReal.ofReal |(ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)).det| *
          F (toC.symm (Complex.exp w)) :=
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_halfStrip
          (fun w _ => (hasFDerivAt_exp_real w).hasFDerivWithinAt) injOn_exp_halfStrip _
    _ = _ := by simp_rw [det_mul_real, abs_of_nonneg (Complex.normSq_nonneg _)]

/-- **The flat density of |U₀|².** On the half strip: |e^w|² |U₀(e^w)|² ≤ ½ (Σ_j flatVel Ψ_j(w))². -/
theorem combU_flat_le (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1) (w : ℂ) :
    Complex.normSq (Complex.exp w) *
        (‖(combU A s t).val (toC.symm (Complex.exp w)) 0‖ ^ 2 +
          ‖(combU A s t).val (toC.symm (Complex.exp w)) 1‖ ^ 2) ≤
      (1 / 2) * (∑ j : Fin 6, flatVel (psi A 0 j) w) ^ 2 := by
  set x := toC.symm (Complex.exp w)
  have hx : toC x = Complex.exp w := toC.apply_symm_apply _
  have hz : toC x ≠ 0 := by rw [hx]; exact Complex.exp_ne_zero w
  rw [combU_val, combU_val,
    vel_comb (psi A 0) (fun j => A.coeff 0 j 0) (fun j => trial_streamHyp _) _ _ hz hx.symm, hx]
  have hN : Complex.normSq (Complex.exp w) ≠ 0 := (Complex.normSq_pos.2 (Complex.exp_ne_zero w)).ne'
  have hc : ‖((Real.sqrt 2 : ℂ))⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hc, ← mul_assoc, ← mul_assoc, mul_comm (Complex.normSq _) (1 / 2), mul_assoc (1 / 2),
    mul_inv_cancel₀ hN, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h := sqrt_comb_le Finset.univ (fun j : Fin 6 => monoC s t j)
    (fun j : Fin 6 => dξ (psi A 0 j) w) (fun j : Fin 6 => dθ (psi A 0 j) w)
  have h2 : ∑ j : Fin 6, ‖monoC s t j‖ *
      √(‖dξ (psi A 0 j) w‖ ^ 2 + ‖dθ (psi A 0 j) w‖ ^ 2) ≤ ∑ j : Fin 6, flatVel (psi A 0 j) w :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (Real.sqrt_nonneg _) (ha j)
  have h3 := h.trans h2
  have hnn : 0 ≤ ‖∑ j : Fin 6, monoC s t j * dξ (psi A 0 j) w‖ ^ 2 +
      ‖∑ j : Fin 6, monoC s t j * dθ (psi A 0 j) w‖ ^ 2 := by positivity
  calc _ = (√(‖∑ j : Fin 6, monoC s t j * dξ (psi A 0 j) w‖ ^ 2 +
      ‖∑ j : Fin 6, monoC s t j * dθ (psi A 0 j) w‖ ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2

/-! ## Symmetry, null lines, cells -/

/-- Complex conjugation preserves Lebesgue measure on ℂ. -/
theorem conj_measurePreserving : MeasurePreserving (starRingEnd ℂ) volume volume := by
  have h1 := Complex.volume_preserving_equiv_real_prod
  have h2 : MeasurePreserving (Prod.map id Neg.neg) (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have h3 := (h1.symm _).comp (h2.comp h1)
  have heq : (starRingEnd ℂ : ℂ → ℂ) =
      Complex.measurableEquivRealProd.symm ∘ Prod.map id Neg.neg ∘ Complex.measurableEquivRealProd := by
    funext z
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  rw [heq]; exact h3

lemma conj_measurableEmbedding : MeasurableEmbedding (starRingEnd ℂ) :=
  (Complex.conjLIE.toHomeomorph.toMeasurableEquiv).measurableEmbedding

/-- A vertical line {re = a} is null in ℂ. -/
lemma re_line_null (a : ℝ) : volume {w : ℂ | w.re = a} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := {a} ×ˢ univ) (measurableSet_singleton a |>.prod MeasurableSet.univ).nullMeasurableSet
  have e : Complex.measurableEquivRealProd ⁻¹' ({a} ×ˢ univ) = {w : ℂ | w.re = a} := by
    ext w; simp [Complex.measurableEquivRealProd]
  rw [← e, h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- A horizontal line {im = b} is null in ℂ. -/
lemma im_line_null (b : ℝ) : volume {w : ℂ | w.im = b} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := univ ×ˢ {b}) (MeasurableSet.univ.prod (measurableSet_singleton b)).nullMeasurableSet
  have e : Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {b}) = {w : ℂ | w.im = b} := by
    ext w; simp [Complex.measurableEquivRealProd]
  rw [← e, h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- The flat grid lines. -/
def flatLines : Set ℂ :=
  (⋃ i ∈ Finset.range 537, {w : ℂ | w.re = bx i}) ∪
    ⋃ c ∈ Finset.range 50, ({w : ℂ | w.im = θk c} ∪ {w : ℂ | w.im = -θk c})

lemma flatLines_null : volume flatLines = 0 := by
  refine measure_union_null ?_ ?_
  · refine nonpos_iff_eq_zero.1 ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
    exact Finset.sum_eq_zero fun i _ => re_line_null _
  · refine nonpos_iff_eq_zero.1 ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
    exact Finset.sum_eq_zero fun c _ => measure_union_null (im_line_null _) (im_line_null _)

/-- The open cells of the outer strips. -/
def outerCells : Set ℂ := ⋃ i ∈ outerStrips, ⋃ c ∈ Finset.range 49, cell i c

/-- **Cover.** Every w with log 1600 ≤ re w ≤ ξL and |im w| < π, off the grid lines, lies in an outer cell
or its mirror. -/
lemma outer_cover {w : ℂ} (h1 : Real.log 1600 ≤ w.re) (h2 : w.re ≤ ξL) (h3 : |w.im| < π)
    (hn : w ∉ flatLines) : w ∈ outerCells ∨ conj w ∈ outerCells := by
  have hre_ne : ∀ i < 537, w.re ≠ bx i := fun i hi he =>
    hn (Or.inl (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) he))
  have him_ne : ∀ c < 50, |w.im| ≠ θk c := fun c hc he => by
    apply hn
    refine Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hc)) ?_)
    rcases abs_eq (θk_nonneg' (by omega : c ≤ 49)) |>.1 he with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hL0 : 0 < Real.log 1600 := Real.log_pos (by norm_num)
  obtain ⟨i, hi, hIi⟩ := exists_cell (t := bx) (n := 536) (y := w.re) (by norm_num)
    ⟨by rw [bx_zero]; linarith, h2⟩
  have hθ : |w.im| ∈ Icc (θk 0) (θk 49) := by rw [θk_zero, θk_last]; exact ⟨abs_nonneg _, h3.le⟩
  obtain ⟨c, hc, hIc⟩ := exists_cell (t := θk) (n := 49) (by norm_num) hθ
  have hIo : w.re ∈ Ioo (bx i) (bx (i + 1)) :=
    ⟨lt_of_le_of_ne hIi.1 (hre_ne i (by omega)).symm, lt_of_le_of_ne hIi.2 (hre_ne (i + 1) (by omega))⟩
  have hJo : |w.im| ∈ Ioo (θk c) (θk (c + 1)) :=
    ⟨lt_of_le_of_ne hIc.1 (him_ne c (by omega)).symm, lt_of_le_of_ne hIc.2 (him_ne (c + 1) (by omega))⟩
  have hio : i ∈ outerStrips := Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, (h1.trans hIo.2.le)⟩
  rcases le_or_gt 0 w.im with h0 | h0
  · left
    rw [abs_of_nonneg h0] at hJo
    exact mem_biUnion hio (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hc)) ⟨hIo, hJo⟩)
  · right
    rw [abs_of_neg h0] at hJo
    exact mem_biUnion hio (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hc))
      ⟨by simpa using hIo, by simpa using hJo⟩)

/-- Beyond ξL every trial stream has zero flat velocity. -/
lemma flatVel_far (x : ℕ → ℂ) {w : ℂ} (hw : ξL < w.re) : flatVel (trialPsi x) w = 0 := by
  have hev : trialPsi x =ᶠ[nhds w] fun _ => (0 : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with v hv
    exact (trial_streamHyp x).far v hv.le
  have hd : fderiv ℝ (trialPsi x) w = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
  simp [flatVel, dξ, dθ, hd]

lemma measurable_flatVel (Ψ : ℂ → ℂ) : Measurable (flatVel Ψ) := by
  unfold flatVel dξ dθ
  exact (((measurable_fderiv_apply_const ℝ Ψ 1).norm.pow_const 2).add
    ((measurable_fderiv_apply_const ℝ Ψ Complex.I).norm.pow_const 2)).sqrt

/-- Minkowski in L² for a finite sum (ℝ≥0∞ form). -/
lemma lintegral_sum_sq_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (g : ι → α → ℝ≥0∞) (hg : ∀ j, AEMeasurable (g j) μ) :
    (∫⁻ a, (∑ j ∈ s, g j a) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ ∑ j ∈ s, (∫⁻ a, g j a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hs : AEMeasurable (fun a => ∑ k ∈ s, g k a) μ := by
      have h := Finset.aemeasurable_sum s (fun k _ => hg k)
      have e : (fun a => ∑ k ∈ s, g k a) = ∑ k ∈ s, g k := by funext a; exact (Finset.sum_apply a s g).symm
      rw [e]; exact h
    exact (ENNReal.lintegral_Lp_add_le (hg j) hs (by norm_num)).trans (add_le_add le_rfl ih)

/-- Set integral over a finite union of sets is at most the sum. -/
lemma setLIntegral_biUnion_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (t : ι → Set α) (f : α → ℝ≥0∞) : ∫⁻ a in ⋃ i ∈ s, t i, f a ∂μ ≤ ∑ i ∈ s, ∫⁻ a in t i, f a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- **Per cell**: ∫_cell ½(Σ_j flatVel_j)² ≤ ½ m². -/
lemma cell_sq_le (A : TrialData.TrialArchive) (i c : ℕ) :
    ∫⁻ w in cell i c, ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 0 j) w) ^ 2) ≤
      ENNReal.ofReal (1 / 2) * mC A i c ^ 2 := by
  have hpt : ∀ w, ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 0 j) w) ^ 2) =
      ENNReal.ofReal (1 / 2) * (∑ j : Fin 6, ENNReal.ofReal (flatVel (psi A 0 j) w)) ^ (2 : ℝ) := fun w => by
    rw [ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (p := ∑ j : Fin 6, flatVel (psi A 0 j) w) (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun j : Fin 6 => flatVel (psi A 0 j) w)
        (fun j _ => Real.sqrt_nonneg _), ENNReal.rpow_two]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_left' ?_ _
  have hM := lintegral_sum_sq_le (volume.restrict (cell i c)) Finset.univ
    (fun j : Fin 6 => fun w => ENNReal.ofReal (flatVel (psi A 0 j) w))
    (fun j => (measurable_flatVel _).ennreal_ofReal.aemeasurable)
  have hmC : mC A i c = ∑ j : Fin 6, (∫⁻ w in cell i c, ENNReal.ofReal (flatVel (psi A 0 j) w) ^ (2 : ℝ)) ^
      (1 / 2 : ℝ) := by
    simp only [mC, cellMass, ENNReal.rpow_two]
  rw [hmC]
  have h2 := ENNReal.rpow_le_rpow hM (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two] at h2
  exact h2

/-- **The outer flat bound.** ∫ over {ξ ≥ log 1600, |θ| < π} of ½(Σ_j flatVel_j)² ≤ W[6]² (as `progW6sq`). -/
theorem outer_flat_le (A : TrialData.TrialArchive) :
    ∫⁻ w in halfStrip ∩ {w : ℂ | Real.log 1600 ≤ w.re},
      ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 0 j) w) ^ 2) ≤ progW6sq A := by
  set G : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 0 j) w) ^ 2) with hGdef
  have hGc : ∀ w, G (conj w) = G w := fun w => by
    simp only [hGdef, psi, StrainFlat.trial_flatVel_conj]
  have hcov : halfStrip ∩ {w : ℂ | Real.log 1600 ≤ w.re} ⊆
      ((outerCells ∪ (starRingEnd ℂ) ⁻¹' outerCells) ∪ flatLines) ∪ {w : ℂ | ξL < w.re} := by
    intro w ⟨hw, hL⟩
    by_cases hfar : ξL < w.re
    · exact Or.inr hfar
    left
    by_cases hn : w ∈ flatLines
    · exact Or.inr hn
    left
    exact outer_cover hL (not_lt.1 hfar) (abs_lt.2 ⟨hw.2.1, hw.2.2⟩) hn
  have hfl : ∫⁻ w in flatLines, G w = 0 := setLIntegral_measure_zero _ _ flatLines_null
  have hfar : ∫⁻ w in {w : ℂ | ξL < w.re}, G w = 0 := by
    refine (setLIntegral_congr_fun (measurableSet_lt measurable_const Complex.measurable_re)
      fun w hw => ?_).trans lintegral_zero
    simp only [hGdef, psi, flatVel_far _ hw, Finset.sum_const_zero]; simp
  have hconj : ∫⁻ w in (starRingEnd ℂ) ⁻¹' outerCells, G w = ∫⁻ w in outerCells, G w := by
    rw [← conj_measurePreserving.setLIntegral_comp_preimage_emb conj_measurableEmbedding G outerCells]
    have hOC : MeasurableSet outerCells := by
      unfold outerCells cell
      exact Finset.measurableSet_biUnion _ fun i _ => Finset.measurableSet_biUnion _ fun c _ =>
        (measurableSet_Ioo.preimage Complex.measurable_re).inter
          (measurableSet_Ioo.preimage Complex.measurable_im)
    exact setLIntegral_congr_fun (Complex.continuous_conj.measurable hOC) fun w _ => (hGc w).symm
  have hcells : ∫⁻ w in outerCells, G w ≤ ENNReal.ofReal (1 / 2) * progW6sq A := by
    unfold outerCells
    refine (setLIntegral_biUnion_le _ _ _ _).trans ?_
    rw [progW6sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (setLIntegral_biUnion_le _ _ _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => cell_sq_le A i c
  calc ∫⁻ w in halfStrip ∩ {w : ℂ | Real.log 1600 ≤ w.re}, G w
      ≤ ∫⁻ w in ((outerCells ∪ (starRingEnd ℂ) ⁻¹' outerCells) ∪ flatLines) ∪ {w : ℂ | ξL < w.re}, G w :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ w in outerCells, G w) + (∫⁻ w in (starRingEnd ℂ) ⁻¹' outerCells, G w) +
          (∫⁻ w in flatLines, G w) + (∫⁻ w in {w : ℂ | ξL < w.re}, G w) := by
        refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
        refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
        exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (1 / 2) * progW6sq A + ENNReal.ofReal (1 / 2) * progW6sq A := by
        rw [hfl, hfar, hconj, add_zero, add_zero]; exact add_le_add hcells hcells
    _ = progW6sq A := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

lemma radius_symm_exp (w : ℂ) : radius (toC.symm (Complex.exp w)) = Real.exp w.re := by
  rw [← norm_toC, toC.apply_symm_apply, Complex.norm_exp]

/-- **∫_{r ≥ 1600} |U₀|² dx ≤ W[6]²** (as `progW6sq`, ℝ≥0∞). -/
theorem outer_L2_le (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1) :
    ∫⁻ x in innerSetᶜ, ENNReal.ofReal (‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2) ∂dx ≤
      progW6sq A := by
  have hL : MeasurableSet {w : ℂ | Real.log 1600 ≤ w.re} := measurableSet_le measurable_const Complex.measurable_re
  rw [← lintegral_indicator measurableSet_innerSet.compl, lintegral_dx_eq_halfStrip]
  refine le_trans ?_ (outer_flat_le A)
  rw [Set.inter_comm, ← setLIntegral_indicator hL]
  refine lintegral_mono fun w => ?_
  by_cases hx : toC.symm (Complex.exp w) ∈ innerSetᶜ
  · have hr : 1600 ≤ Real.exp w.re := by
      have : ¬ radius (toC.symm (Complex.exp w)) < 1600 := hx
      rw [radius_symm_exp] at this; exact not_lt.1 this
    have hwL : w ∈ {w : ℂ | Real.log 1600 ≤ w.re} := by
      show Real.log 1600 ≤ w.re
      rw [← Real.log_exp w.re]; exact Real.log_le_log (by norm_num) hr
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hwL,
      ← ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (combU_flat_le A s t ha w)
  · rw [Set.indicator_of_notMem hx, mul_zero]; exact zero_le'

/-- **Slot sw6 from the certified weight.** -/
theorem slot_sw6 (A : TrialData.TrialArchive) (hW : progW6sq A ≤ ENNReal.ofReal (stored 6) ^ 2)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1)
    (φ : Point → Idx → ℝ) (hm : Measurable φ) {B : ℝ} (hB : ∀ x k, |φ x k| ≤ B) {b : ℝ}
    (hout : ∀ x, x ∉ innerSet → φ x 0 ^ 2 + φ x 1 ^ 2 ≤ b ^ 2) (y : VK.E₁) :
    ‖inner ℂ y (transOpOf (innerSetᶜ.indicator φ) (VK.trialU (trialV A) s t))‖ ≤ chainSw 6 * ‖y‖ * |b| := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0) 0)
  have hS := measurableSet_innerSet.compl
  have hmO : Measurable (innerSetᶜ.indicator φ) := hm.indicator hS
  have ind_le : ∀ x k, |innerSetᶜ.indicator φ x k| ≤ B := fun x k => by
    by_cases hx : x ∈ innerSetᶜ
    · rw [Set.indicator_of_mem hx]; exact hB x k
    · rw [Set.indicator_of_notMem hx]; simpa using hB0
  set f : Point → ℝ := fun x => ‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2 with hfdef
  have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
  have hvc : Continuous (combU A s t).val := (combU A s t).lip.continuous
  have hfc : Continuous f := ((continuous_apply 0).comp hvc).norm.pow 2 |>.add
    (((continuous_apply 1).comp hvc).norm.pow 2)
  have hlin := outer_L2_le A s t ha
  have hfin : ∫⁻ x in innerSetᶜ, ENNReal.ofReal (f x) ∂dx < ⊤ :=
    lt_of_le_of_lt (hlin.trans hW) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hvi : IntegrableOn f innerSetᶜ dx :=
    ⟨hfc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)).2 hfin⟩
  rw [transOpOf_eq hmO ind_le, trialU_comb A s t]
  refine (Move.Sym.sw6_route (rotKappa 1) φ hmO B ind_le (combU A s t) hout hvi y).trans ?_
  have hS6 : 0 ≤ stored 6 := by rw [stored_6]; norm_num
  have hint : ∫ x in innerSetᶜ, f x ∂dx ≤ stored 6 ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hfc.aestronglyMeasurable]
    have := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hlin.trans hW)
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hS6] at this
  have hsq : Real.sqrt (∫ x in innerSetᶜ, f x ∂dx) ≤ chainSw 6 := by
    refine (Real.sqrt_le_sqrt hint).trans ?_
    rw [Real.sqrt_sq hS6]; exact stored_le_weight 6 hS6
  calc ‖y‖ * (|b| * Real.sqrt (∫ x in innerSetᶜ, f x ∂dx)) ≤ ‖y‖ * (|b| * chainSw 6) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)) (norm_nonneg _)
    _ = chainSw 6 * ‖y‖ * |b| := by ring

#print axioms slot_sw6

#print axioms outer_flat_le

#print axioms outer_cover

#print axioms lintegral_dx_eq_halfStrip
#print axioms combU_flat_le

end Karman.Wake.MoveW
