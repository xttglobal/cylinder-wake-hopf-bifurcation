import Karman.TransportCx
import Karman.MoveWeightsOut2

/-!
# The weights W[3], W[4] of the jet record and the complex transport slots of `BaseRem`

`jet.py:weights` (fb00dd7, lines 73–112), on the joint run, with the per-strip, per-cell quantities `m` (direct
velocity mass) and `n` (adjoint strain mass·e^{−x}) of `MoveWeights.lean` (same convention: every quantity is the
TRUE one of the Lean order stream, in ℝ≥0∞, on the open cell), forms over ALL 536 strips:
* W[4]² = Σ_{all strips} Σ_cells m²   (`progW4sq`; the program takes the root for k = 4),
* W[3]  = Σ_{all strips} Σ_cells m·n  (`progW3`; no root for k = 3).
`compare` (jet.py:58–60) asserts W[k] ≤ d['weights'][k] = `JetData.stored k`. The program's W[k] encloses the true
quantity from above (interval cell sups, directed rounding, upper enclosures of e^{−x}), so
`MoveWeights34Certified` is the comparison the program makes, on the Lean objects: a (b) premise, record
`proof/test-jet.txt`.

Through the change of variables x = e^w on all of Ω (`lintegral_dx_eq_halfStrip`), the flat density bounds
`combU_flat_le`, `combZU_flat_le` and the cell bounds `cell_sq_le`, `cell_both_le`, now over every strip:
∫_Ω |U₀|² ≤ `progW4sq` (`all_L2_le`) and ∫_Ω √2|sym∇Z₀||U₀| ≤ `progW3` (`all_both_le`).

The slots (`slotC_sw4`, `slotC_sw3`, `slotC_adj`): for a complex field β with essentially bounded parts and
N(β(x)) ≤ M on the trial supports {x ∈ Ω, radius x < exp ξL} (N = `Move.nucSq`^{1/2}, the trace norm of
[Re β, Im β], = |β| for real β), with factor 1; and the same with the Euclidean bound |β(x)| ≤ M at the cost of
√2 (`slotE_*`), since N(β) ≤ √2|β| and this is sharp pointwise (see `TransportCx.lean`).
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real Filter
open scoped ENNReal ComplexConjugate
open Karman.Wake TrialStream JetData Karman.Hermite1D

/-! ## The weights -/

/-- W[4]² (before the root) of `jet.py:weights`: Σ over all strips and cells of m². -/
def progW4sq (A : TrialData.TrialArchive) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range 536, ∑ c ∈ Finset.range 49, mC A i c ^ 2

/-- W[3] of `jet.py:weights`: Σ over all strips and cells of m·n. -/
def progW3 (A : TrialData.TrialArchive) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range 536, ∑ c ∈ Finset.range 49, mC A i c * nC A i c

/-- **The (b) premise of the two `BaseRem` weights.** `jet.py:compare` (lines 58–60) on the joint run:
W[4] ≤ `d['weights'][4]` (squared, the program takes the root for k = 4) and W[3] ≤ `d['weights'][3]`, with W[k]
the true quantity of the Lean order streams. Record `proof/test-jet.txt`. -/
def MoveWeights34Certified (A : TrialData.TrialArchive) : Prop :=
  progW4sq A ≤ ENNReal.ofReal (JetData.stored 4) ^ 2 ∧ progW3 A ≤ ENNReal.ofReal (JetData.stored 3)

theorem stored_3_nonneg : 0 ≤ JetData.stored 3 := by rw [stored_3]; norm_num
theorem stored_4_nonneg : 0 ≤ JetData.stored 4 := by rw [stored_4]; norm_num

/-! ## The cover of the whole flat half strip -/

/-- The open cells of all strips. -/
def allCells : Set ℂ := ⋃ i ∈ Finset.range 536, ⋃ c ∈ Finset.range 49, cell i c

lemma all_cover {w : ℂ} (h1 : 0 < w.re) (h2 : w.re ≤ ξL) (h3 : |w.im| < π)
    (hn : w ∉ flatLines) : w ∈ allCells ∨ conj w ∈ allCells := by
  have hre_ne : ∀ i < 537, w.re ≠ bx i := fun i hi he =>
    hn (Or.inl (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) he))
  have him_ne : ∀ c < 50, |w.im| ≠ θk c := fun c hc he => by
    apply hn
    refine Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hc)) ?_)
    rcases abs_eq (θk_nonneg' (by omega : c ≤ 49)) |>.1 he with h | h
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨i, hi, hIi⟩ := exists_cell (t := bx) (n := 536) (y := w.re) (by norm_num)
    ⟨by rw [bx_zero]; linarith, h2⟩
  have hθ : |w.im| ∈ Icc (θk 0) (θk 49) := by rw [θk_zero, θk_last]; exact ⟨abs_nonneg _, h3.le⟩
  obtain ⟨c, hc, hIc⟩ := exists_cell (t := θk) (n := 49) (by norm_num) hθ
  have hIo : w.re ∈ Ioo (bx i) (bx (i + 1)) :=
    ⟨lt_of_le_of_ne hIi.1 (hre_ne i (by omega)).symm, lt_of_le_of_ne hIi.2 (hre_ne (i + 1) (by omega))⟩
  have hJo : |w.im| ∈ Ioo (θk c) (θk (c + 1)) :=
    ⟨lt_of_le_of_ne hIc.1 (him_ne c (by omega)).symm, lt_of_le_of_ne hIc.2 (him_ne (c + 1) (by omega))⟩
  have hio : i ∈ Finset.range 536 := Finset.mem_range.2 hi
  rcases le_or_gt 0 w.im with h0 | h0
  · left
    rw [abs_of_nonneg h0] at hJo
    exact mem_biUnion hio (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hc)) ⟨hIo, hJo⟩)
  · right
    rw [abs_of_neg h0] at hJo
    exact mem_biUnion hio (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hc))
      ⟨by simpa using hIo, by simpa using hJo⟩)

/-- **Cover of the whole half strip, generic.** If H is bounded on each cell by K i, on each mirror cell by
K i ∘ conj, and vanishes beyond ξL, then ∫ over the half strip of H ≤ 2 Σ_i Σ_c ∫_cell K i. -/
theorem all_cover_bound (H : ℂ → ℝ≥0∞) (K : ℕ → ℂ → ℝ≥0∞)
    (hcell : ∀ i < 536, ∀ c < 49, ∀ w ∈ cell i c, H w ≤ K i w)
    (hmir : ∀ i < 536, ∀ c < 49, ∀ w : ℂ, conj w ∈ cell i c → H w ≤ K i (conj w))
    (hfar : ∀ w : ℂ, ξL < w.re → H w = 0) :
    ∫⁻ w in halfStrip, H w ≤
      2 * ∑ i ∈ Finset.range 536, ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c, K i w := by
  have hcov : halfStrip ⊆
      ((allCells ∪ (starRingEnd ℂ) ⁻¹' allCells) ∪ flatLines) ∪ {w : ℂ | ξL < w.re} := by
    intro w hw
    by_cases hfr : ξL < w.re
    · exact Or.inr hfr
    left
    by_cases hn : w ∈ flatLines
    · exact Or.inr hn
    left
    exact all_cover hw.1 (not_lt.1 hfr) (abs_lt.2 ⟨hw.2.1, hw.2.2⟩) hn
  have hfl : ∫⁻ w in flatLines, H w = 0 := setLIntegral_measure_zero _ _ flatLines_null
  have hfar' : ∫⁻ w in {w : ℂ | ξL < w.re}, H w = 0 :=
    (setLIntegral_congr_fun (measurableSet_lt measurable_const Complex.measurable_re)
      fun w hw => hfar w hw).trans lintegral_zero
  have hS : ∫⁻ w in allCells, H w ≤
      ∑ i ∈ Finset.range 536, ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c, K i w := by
    unfold allCells
    refine (setLIntegral_biUnion_le _ _ _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    refine (setLIntegral_biUnion_le _ _ _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    exact setLIntegral_mono' (measurableSet_cell i c)
      (hcell i (Finset.mem_range.1 hi) c (Finset.mem_range.1 hc))
  have hM : ∫⁻ w in (starRingEnd ℂ) ⁻¹' allCells, H w ≤
      ∑ i ∈ Finset.range 536, ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c, K i w := by
    have e : (starRingEnd ℂ) ⁻¹' allCells =
        ⋃ i ∈ Finset.range 536, ⋃ c ∈ Finset.range 49, (starRingEnd ℂ) ⁻¹' cell i c := by
      unfold allCells; simp only [Set.preimage_iUnion]
    rw [e]
    refine (setLIntegral_biUnion_le _ _ _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    refine (setLIntegral_biUnion_le _ _ _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    have hm : MeasurableSet ((starRingEnd ℂ) ⁻¹' cell i c) :=
      Complex.continuous_conj.measurable (measurableSet_cell i c)
    calc ∫⁻ w in (starRingEnd ℂ) ⁻¹' cell i c, H w
        ≤ ∫⁻ w in (starRingEnd ℂ) ⁻¹' cell i c, K i (starRingEnd ℂ w) :=
          setLIntegral_mono' hm fun w hw =>
            hmir i (Finset.mem_range.1 hi) c (Finset.mem_range.1 hc) w hw
      _ = ∫⁻ w in cell i c, K i w :=
          conj_measurePreserving.setLIntegral_comp_preimage_emb conj_measurableEmbedding (K i) (cell i c)
  calc ∫⁻ w in halfStrip, H w
      ≤ ∫⁻ w in ((allCells ∪ (starRingEnd ℂ) ⁻¹' allCells) ∪ flatLines) ∪ {w : ℂ | ξL < w.re}, H w :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ w in allCells, H w) + (∫⁻ w in (starRingEnd ℂ) ⁻¹' allCells, H w) +
          (∫⁻ w in flatLines, H w) + (∫⁻ w in {w : ℂ | ξL < w.re}, H w) := by
        refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
        refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
        exact lintegral_union_le _ _ _
    _ ≤ _ := by
        rw [hfl, hfar', add_zero, add_zero, two_mul]; exact add_le_add hS hM

/-! ## ∫_Ω |U₀|² ≤ W[4]² -/

lemma flatU_le (A : TrialData.TrialArchive) (s t : ℂ) (ha : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1) (w : ℂ) :
    ENNReal.ofReal (Complex.normSq (Complex.exp w)) *
        ENNReal.ofReal (‖(combU A s t).val (toC.symm (Complex.exp w)) 0‖ ^ 2 +
          ‖(combU A s t).val (toC.symm (Complex.exp w)) 1‖ ^ 2) ≤
      ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 0 j) w) ^ 2) := by
  rw [← ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (combU_flat_le A s t ha w)

/-- **∫_Ω |U₀|² dx ≤ W[4]²** (as `progW4sq`, ℝ≥0∞). -/
theorem all_L2_le (A : TrialData.TrialArchive) (s t : ℂ) (ha : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2) ∂dx ≤ progW4sq A := by
  rw [lintegral_dx_eq_halfStrip]
  refine (all_cover_bound _ (fun _ w => ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 0 j) w) ^ 2))
    ?_ ?_ ?_).trans ?_
  · intro i _ c _ w _
    exact flatU_le A s t ha w
  · intro i _ c _ w _
    simpa only [psi, StrainFlat.trial_flatVel_conj] using flatU_le A s t ha w
  · intro w hw
    refine le_antisymm ((flatU_le A s t ha w).trans (le_of_eq ?_)) bot_le
    simp only [psi, flatVel_far _ hw, Finset.sum_const_zero]; simp
  · calc 2 * ∑ i ∈ Finset.range 536, ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c,
          ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 0 j) w) ^ 2)
        ≤ 2 * (ENNReal.ofReal (1 / 2) * progW4sq A) := by
          refine mul_le_mul_left' ?_ 2
          rw [progW4sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun c _ => cell_sq_le A i c
      _ = progW4sq A := by
          rw [two_mul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-! ## ∫_Ω √2|sym∇Z₀||U₀| ≤ W[3] -/

lemma flatZU_cell (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (ha' : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1) {i c : ℕ} (hi : i < 536) (hc : c < 49)
    {w : ℂ} (hw : w ∈ cell i c ∨ conj w ∈ cell i c) :
    ENNReal.ofReal (Complex.normSq (Complex.exp w)) * ENNReal.ofReal (F8 A s t t' (toC.symm (Complex.exp w))) ≤
      ENNReal.ofReal ((1 / 2) * Real.exp (-bx i) *
        ((∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w)) := by
  rw [← ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((combZU_flat_le A s t t' ha ha' (hd_cell A 1 hi hc hw)).trans ?_)
  have hre := re_cell hw
  have hTV : 0 ≤ (∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w :=
    mul_nonneg (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)) hTV

/-- **∫_Ω √2|sym∇Z₀||U₀| dx ≤ W[3]** (as `progW3`, ℝ≥0∞). -/
theorem all_both_le (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (ha' : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (F8 A s t t' x) ∂dx ≤ progW3 A := by
  rw [lintegral_dx_eq_halfStrip]
  refine (all_cover_bound _ (fun i w => ENNReal.ofReal ((1 / 2) * Real.exp (-bx i) *
      ((∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w))) ?_ ?_ ?_).trans ?_
  · intro i hi c hc w hw
    exact flatZU_cell A s t t' ha ha' hi hc (Or.inl hw)
  · intro i hi c hc w hw
    have := flatZU_cell A s t t' ha ha' hi hc (Or.inr hw)
    simpa only [psi, StrainFlat.trial_flatStrain_conj, StrainFlat.trial_flatVel_conj] using this
  · intro w hw
    refine le_antisymm ?_ bot_le
    rw [← ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal (combZU_flat_le A s t t' ha ha'
      fun j => differentiableAt_far _ hw)).trans (le_of_eq ?_)
    simp only [psi, flatStrain_far _ hw, Finset.sum_const_zero]; simp
  · calc 2 * ∑ i ∈ Finset.range 536, ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c,
          ENNReal.ofReal ((1 / 2) * Real.exp (-bx i) *
            ((∑ j : Fin 6, flatStrain (psi A 1 j) w) * ∑ j : Fin 6, flatVel (psi A 0 j) w))
        ≤ 2 * (ENNReal.ofReal (1 / 2) * progW3 A) := by
          refine mul_le_mul_left' ?_ 2
          rw [progW3, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun c _ => cell_both_le A i c
      _ = progW3 A := by
          rw [two_mul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-! ## The trial fields vanish beyond exp ξL -/

lemma combU_far (A : TrialData.TrialArchive) (s t : ℂ) {y : Point} (hy : Real.exp ξL ≤ radius y)
    (k : Idx) : (combU A s t).val y k = 0 := by
  have hf : ∀ j : Fin 6, fderiv ℝ (liftStream (psi A 0 j) (A.coeff 0 j 0)) y = 0 :=
    fun j => (trial_streamHyp _).fderiv_liftStream_far hy
  rw [combU_val]
  simp [curlOf, hf]

lemma combZ_far (A : TrialData.TrialArchive) (s t : ℂ) {y : Point} (hy : Real.exp ξL ≤ radius y)
    (k : Idx) : (combZ A s t).val y k = 0 := by
  have hf : ∀ j : Fin 6, fderiv ℝ (liftStream (psi A 1 j) (A.coeff 1 j 0)) y = 0 :=
    fun j => (trial_streamHyp _).fderiv_liftStream_far hy
  rw [combZ_val_fun]
  simp [curlOf, hf]

lemma continuous_radius' : Continuous radius := by
  unfold radius
  exact ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt

lemma combZ_symD_far (A : TrialData.TrialArchive) (s t : ℂ) {y : Point} (hy : Real.exp ξL < radius y) :
    ∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val y i k‖ ^ 2 = 0 := by
  have hev : (combZ A s t).val =ᶠ[nhds y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_radius').mem_nhds hy] with x hx
    funext k; exact combZ_far A s t hx.le k
  have hd : ∀ i, partialD i (combZ A s t).val y = 0 := fun i => by
    unfold partialD
    rw [hev.fderiv_eq]; simp
  simp [Move.Sym.symD, hd]

lemma measSet_Omega : MeasurableSet Ω := by
  show MeasurableSet {x : Point | 1 < radius x}
  exact measurableSet_lt measurable_const continuous_radius'.measurable

/-! ## The slots, against N(β) on the trial supports (factor 1) -/

/-- **(sw4)** ‖⟨y, 𝒯_ℂ(β) U⟩‖ ≤ w₄ ‖y‖ M when N(β) ≤ M on the trial supports and W[4] is certified. -/
theorem slotC_sw4 (A : TrialData.TrialArchive) (hW : progW4sq A ≤ ENNReal.ofReal (stored 4) ^ 2)
    {β : Point → Idx → ℂ} (hβ : EssBC β) {M : ℝ} (hM0 : 0 ≤ M)
    (hβM : ∀ᵐ x, x ∈ Ω → radius x < Real.exp ξL → Move.nucSq (β x) ≤ M ^ 2)
    (s t : ℂ) (ha : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1) (y : VK.E₁) :
    ‖inner ℂ y (transOpCAE β (VK.trialU (trialV A) s t))‖ ≤ chainSw 4 * ‖y‖ * M := by
  rw [trialU_comb A s t]
  refine (Move.Sym.transOpC_trial_le hβ (combU A s t) y).trans ?_
  have hV0 : ∀ x, 0 ≤ ‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2 := fun x => by positivity
  have hVc : Continuous fun x => ‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2 := by
    have hvc : Continuous (combU A s t).val := (combU A s t).lip.continuous
    exact ((continuous_apply 0).comp hvc).norm.pow 2 |>.add (((continuous_apply 1).comp hvc).norm.pow 2)
  have hlin := all_L2_le A s t ha
  have hVI : Integrable (fun x => ‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2) dx :=
    ⟨hVc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hV0)).2
      (lt_of_le_of_lt (hlin.trans hW) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))⟩
  have hS4 := stored_4_nonneg
  have hint : ∫ x, (‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2) ∂dx ≤ stored 4 ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hV0) hVc.aestronglyMeasurable]
    have := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hlin.trans hW)
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hS4] at this
  have h1 : ∀ᵐ x ∂dx, (x ∈ Ω → radius x < Real.exp ξL → Move.nucSq (β x) ≤ M ^ 2) := ae_restrict_of_ae hβM
  have hΩ : ∀ᵐ x ∂dx, x ∈ Ω := ae_restrict_mem measSet_Omega
  have hmono : ∫ x, Move.nucSq (β x) * (‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2) ∂dx ≤
      ∫ x, M ^ 2 * (‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2) ∂dx := by
    refine integral_mono_ae (Move.Sym.integrable_nucV hβ (combU A s t)) (hVI.const_mul _) ?_
    filter_upwards [h1, hΩ] with x h hx
    by_cases hr : radius x < Real.exp ξL
    · exact mul_le_mul_of_nonneg_right (h hx hr) (hV0 x)
    · have e0 := combU_far A s t (not_lt.1 hr) 0
      have e1 := combU_far A s t (not_lt.1 hr) 1
      simp [e0, e1]
  have h2 : ∫ x, M ^ 2 * (‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2) ∂dx ≤
      (M * stored 4) ^ 2 := by
    rw [integral_const_mul, mul_pow]; exact mul_le_mul_of_nonneg_left hint (sq_nonneg M)
  have hsq : Real.sqrt (∫ x, Move.nucSq (β x) *
      (‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2) ∂dx) ≤ M * chainSw 4 := by
    refine (Real.sqrt_le_sqrt (hmono.trans h2)).trans ?_
    rw [Real.sqrt_sq (mul_nonneg hM0 hS4)]
    exact mul_le_mul_of_nonneg_left (stored_le_weight 4 hS4) hM0
  calc ‖y‖ * Real.sqrt (∫ x, Move.nucSq (β x) *
        (‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2) ∂dx)
      ≤ ‖y‖ * (M * chainSw 4) := mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
    _ = chainSw 4 * ‖y‖ * M := by ring

/-- **(sw3)** ‖⟨Z, 𝒯_ℂ(β) U⟩‖ ≤ w₃ M when N(β) ≤ M on the trial supports and W[3] is certified. -/
theorem slotC_sw3 (A : TrialData.TrialArchive) (hW : progW3 A ≤ ENNReal.ofReal (stored 3))
    {β : Point → Idx → ℂ} (hβ : EssBC β) {M : ℝ} (hM0 : 0 ≤ M)
    (hβM : ∀ᵐ x, x ∈ Ω → radius x < Real.exp ξL → Move.nucSq (β x) ≤ M ^ 2)
    (s : ℂ) (t t' : ℂ) (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (ha' : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1) :
    ‖inner ℂ (VK.trialZ (trialV A) s t) (transOpCAE β (VK.trialU (trialV A) s t'))‖ ≤ chainSw 3 * M := by
  rw [trialZ_comb A s t, trialU_comb A s t']
  refine (Move.Sym.transOpC_both_le hβ (combZ A s t) (combU A s t')).trans ?_
  have hg0 : ∀ x, 0 ≤ F8 A s t t' x := fun x => by unfold F8; positivity
  have hvc : Continuous (combU A s t').val := (combU A s t').lip.continuous
  have hgm : Measurable (F8 A s t t') := by
    unfold F8
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (Move.Sym.measurable_symD _ i k).norm.pow_const 2).sqrt).mul ?_
    exact ((((continuous_apply 0).comp hvc).norm.pow 2).add
      (((continuous_apply 1).comp hvc).norm.pow 2)).sqrt.measurable
  have hlin := all_both_le A s t t' ha ha'
  have hFI : Integrable (F8 A s t t') dx :=
    ⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)).2
      (lt_of_le_of_lt (hlin.trans hW) ENNReal.ofReal_lt_top)⟩
  have hS3 := stored_3_nonneg
  have hint : ∫ x, F8 A s t t' x ∂dx ≤ stored 3 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hgm.aestronglyMeasurable]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlin.trans hW)
    rwa [ENNReal.toReal_ofReal hS3] at this
  obtain ⟨hm, B, hB⟩ := hβ
  have h1 : ∀ᵐ x ∂dx, (x ∈ Ω → radius x < Real.exp ξL → Move.nucSq (β x) ≤ M ^ 2) := ae_restrict_of_ae hβM
  have hΩ : ∀ᵐ x ∂dx, x ∈ Ω := ae_restrict_mem measSet_Omega
  have hmono : ∫ x, Move.Sym.bothC (combZ A s t).val (combU A s t').val β x ∂dx ≤
      ∫ x, M * F8 A s t t' x ∂dx := by
    refine integral_mono_ae (Move.Sym.integrable_bothC (combZ A s t).lip (combU A s t').lip hm hB)
      (hFI.const_mul _) ?_
    filter_upwards [h1, hΩ] with x h hx
    have e : Move.Sym.bothC (combZ A s t).val (combU A s t').val β x =
        Real.sqrt (Move.nucSq (β x)) * F8 A s t t' x := by
      unfold Move.Sym.bothC F8; ring
    rw [e]
    by_cases hr : radius x < Real.exp ξL
    · refine mul_le_mul_of_nonneg_right ?_ (hg0 x)
      calc Real.sqrt (Move.nucSq (β x)) ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (h hx hr)
        _ = M := Real.sqrt_sq hM0
    · have e0 := combU_far A s t' (not_lt.1 hr) 0
      have e1 := combU_far A s t' (not_lt.1 hr) 1
      simp [F8, e0, e1]
  calc ∫ x, Move.Sym.bothC (combZ A s t).val (combU A s t').val β x ∂dx
      ≤ ∫ x, M * F8 A s t t' x ∂dx := hmono
    _ = M * ∫ x, F8 A s t t' x ∂dx := integral_const_mul _ _
    _ ≤ M * chainSw 3 := mul_le_mul_of_nonneg_left (hint.trans (stored_le_weight 3 hS3)) hM0
    _ = chainSw 3 * M := mul_comm _ _

/-- **(adj)** ‖⟨Z, 𝒯_ℂ(β) y⟩‖ ≤ M ‖Z‖ ‖y‖ / 0.186 for every y when N(β) ≤ M on the trial supports. -/
theorem slotC_adj (A : TrialData.TrialArchive)
    {β : Point → Idx → ℂ} (hβ : EssBC β) {M : ℝ} (hM0 : 0 ≤ M)
    (hβM : ∀ᵐ x, x ∈ Ω → radius x < Real.exp ξL → Move.nucSq (β x) ≤ M ^ 2)
    (s t : ℂ) (y : VK.E₁) :
    ‖inner ℂ (VK.trialZ (trialV A) s t) (transOpCAE β y)‖ ≤
      M * ‖VK.trialZ (trialV A) s t‖ * ‖y‖ / 0.186 := by
  rw [trialZ_comb A s t]
  refine (Move.Sym.transOpC_trial_left_le hβ (combZ A s t) y).trans ?_
  rw [VK.norm_toVκ]
  have hPI := Move.Sym.integrable_strainNuc hβ (combZ A s t)
  have hSI : Integrable (fun x => 2 * (∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val x i k‖ ^ 2)) dx :=
    ((Move.Sym.integrable_symSq (combZ A s t).lip).const_mul 2).restrict (s := Ω)
  have h1 : ∀ᵐ x ∂dx, (x ∈ Ω → radius x < Real.exp ξL → Move.nucSq (β x) ≤ M ^ 2) := ae_restrict_of_ae hβM
  have hΩ : ∀ᵐ x ∂dx, x ∈ Ω := ae_restrict_mem measSet_Omega
  have hcirc : ∀ᵐ x ∂dx, x ∉ {x : Point | radius x = Real.exp ξL} :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_radius_eq (Real.exp ξL)))
  have hmono : ∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val x i k‖ ^ 2) *
        Move.nucSq (β x) ∂dx ≤
      ∫ x, M ^ 2 * (2 * (∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val x i k‖ ^ 2)) ∂dx := by
    refine integral_mono_ae hPI (hSI.const_mul _) ?_
    filter_upwards [h1, hΩ, hcirc] with x h hx hc
    have hS0 : 0 ≤ 2 * (∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val x i k‖ ^ 2) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    by_cases hr : radius x < Real.exp ξL
    · rw [mul_comm (M ^ 2)]
      exact mul_le_mul_of_nonneg_left (h hx hr) hS0
    · have hgt : Real.exp ξL < radius x :=
        lt_of_le_of_ne (not_lt.1 hr) (fun he => hc he.symm)
      rw [combZ_symD_far A s t hgt]
      simp
  have h2 : ∫ x, M ^ 2 * (2 * (∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val x i k‖ ^ 2)) ∂dx ≤
      (M * ‖combZ A s t‖) ^ 2 := by
    rw [integral_const_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (Move.Sym.two_symSq_le (combZ A s t)) (sq_nonneg M)
  have hsq : Real.sqrt (∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val x i k‖ ^ 2) *
      Move.nucSq (β x) ∂dx) ≤ M * ‖combZ A s t‖ := by
    refine (Real.sqrt_le_sqrt (hmono.trans h2)).trans (le_of_eq ?_)
    exact Real.sqrt_sq (mul_nonneg hM0 (norm_nonneg _))
  have hx1 : ‖VK.ι (rotKappa 1) y‖ ≤ ‖y‖ / 0.186 := by
    refine (VK.norm_ι_le (rotKappa 1) y).trans ?_
    rw [div_eq_mul_one_div, div_eq_mul_one_div ‖y‖]
    exact mul_le_mul_of_nonneg_left inv_sqrt_rot_le' (norm_nonneg _)
  calc Real.sqrt (∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val x i k‖ ^ 2) *
        Move.nucSq (β x) ∂dx) * ‖VK.ι (rotKappa 1) y‖
      ≤ (M * ‖combZ A s t‖) * (‖y‖ / 0.186) :=
        mul_le_mul hsq hx1 (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))
    _ = M * ‖combZ A s t‖ * ‖y‖ / 0.186 := by ring

/-! ## The same against the Euclidean bound |β| ≤ M (factor √2) -/

lemma nucSq_of_eucl {β : Point → Idx → ℂ} {M : ℝ}
    (hβM : ∀ᵐ x, x ∈ Ω → radius x < Real.exp ξL → ‖β x 0‖ ^ 2 + ‖β x 1‖ ^ 2 ≤ M ^ 2) :
    ∀ᵐ x, x ∈ Ω → radius x < Real.exp ξL → Move.nucSq (β x) ≤ (Real.sqrt 2 * M) ^ 2 := by
  filter_upwards [hβM] with x h hx hr
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact (Move.nucSq_le_two (β x)).trans (mul_le_mul_of_nonneg_left (h hx hr) (by norm_num))

theorem slotE_sw4 (A : TrialData.TrialArchive) (hW : progW4sq A ≤ ENNReal.ofReal (stored 4) ^ 2)
    {β : Point → Idx → ℂ} (hβ : EssBC β) {M : ℝ} (hM0 : 0 ≤ M)
    (hβM : ∀ᵐ x, x ∈ Ω → radius x < Real.exp ξL → ‖β x 0‖ ^ 2 + ‖β x 1‖ ^ 2 ≤ M ^ 2)
    (s t : ℂ) (ha : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1) (y : VK.E₁) :
    ‖inner ℂ y (transOpCAE β (VK.trialU (trialV A) s t))‖ ≤ chainSw 4 * ‖y‖ * (Real.sqrt 2 * M) :=
  slotC_sw4 A hW hβ (mul_nonneg (Real.sqrt_nonneg _) hM0) (nucSq_of_eucl hβM) s t ha y

theorem slotE_sw3 (A : TrialData.TrialArchive) (hW : progW3 A ≤ ENNReal.ofReal (stored 3))
    {β : Point → Idx → ℂ} (hβ : EssBC β) {M : ℝ} (hM0 : 0 ≤ M)
    (hβM : ∀ᵐ x, x ∈ Ω → radius x < Real.exp ξL → ‖β x 0‖ ^ 2 + ‖β x 1‖ ^ 2 ≤ M ^ 2)
    (s : ℂ) (t t' : ℂ) (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (ha' : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1) :
    ‖inner ℂ (VK.trialZ (trialV A) s t) (transOpCAE β (VK.trialU (trialV A) s t'))‖ ≤
      chainSw 3 * (Real.sqrt 2 * M) :=
  slotC_sw3 A hW hβ (mul_nonneg (Real.sqrt_nonneg _) hM0) (nucSq_of_eucl hβM) s t t' ha ha'

theorem slotE_adj (A : TrialData.TrialArchive)
    {β : Point → Idx → ℂ} (hβ : EssBC β) {M : ℝ} (hM0 : 0 ≤ M)
    (hβM : ∀ᵐ x, x ∈ Ω → radius x < Real.exp ξL → ‖β x 0‖ ^ 2 + ‖β x 1‖ ^ 2 ≤ M ^ 2)
    (s t : ℂ) (y : VK.E₁) :
    ‖inner ℂ (VK.trialZ (trialV A) s t) (transOpCAE β y)‖ ≤
      (Real.sqrt 2 * M) * ‖VK.trialZ (trialV A) s t‖ * ‖y‖ / 0.186 :=
  slotC_adj A hβ (mul_nonneg (Real.sqrt_nonneg _) hM0) (nucSq_of_eucl hβM) s t y

end Karman.Wake.MoveW

#print axioms Karman.Wake.MoveW.all_L2_le
#print axioms Karman.Wake.MoveW.all_both_le
#print axioms Karman.Wake.MoveW.slotC_sw4
#print axioms Karman.Wake.MoveW.slotC_sw3
#print axioms Karman.Wake.MoveW.slotC_adj
#print axioms Karman.Wake.MoveW.slotE_sw4
#print axioms Karman.Wake.MoveW.slotE_sw3
#print axioms Karman.Wake.MoveW.slotE_adj
#print axioms Karman.Wake.MoveW.stored_3_nonneg
#print axioms Karman.Wake.MoveW.stored_4_nonneg
