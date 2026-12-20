import Karman.MoveWeightsU
import Karman.MoveWeightsCell
import Karman.MoveWeightsRadial
import Karman.MoveRoutesAE
import Karman.StrainFlat
import Karman.StoredWords
import Karman.JetChain

/-!
# Slot sw0 of `move_pair` from the certified weight W[0]

`notes/lean/moving-weights-spec.md`. From `MoveWeightsCertified A` (the program's W[0] ≤ d['weights'][0] on the
true cell sups of the Lean order streams): with M_i = max_cells u (strip i) and the step majorant
F(r) = 2^{-1/2}r⁻¹M_i, |U₀(x)| ≤ F(|x|) for a.e. x of the annulus (`combU_vel_le`, `good_cell`, evenness
`trial_flatVel_conj`), ∫_1^{1600} r log r F² ≤ Σ c_i M_i² ≤ W[0]² (`radial_bound`), so `sw0_route_ae` gives
‖⟨y, 𝒯(1_D g′)U⟩‖ ≤ chainSw 0 · ‖y‖ · e whenever ∫_D |∇g′|² ≤ e².
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate
open Karman.Wake TrialStream JetData Karman.Hermite1D

lemma stripC_pos {i : ℕ} (hi : i < 536) : 0 < stripC i := by
  have hx0 : 0 ≤ bx i := by have := t_mono bx_strict (Nat.zero_le i) hi.le; rwa [bx_zero] at this
  have hxy := bx_strict i hi
  rw [stripC]; have : 0 < bx (i + 1) := lt_of_le_of_lt hx0 hxy
  have : 0 < bx (i + 1) - bx i := by linarith
  positivity

lemma innerStrips_lt {i : ℕ} (hi : i ∈ innerStrips) : i < 536 :=
  Finset.mem_range.1 (Finset.mem_filter.1 hi).1

/-- A term of a finite ℝ≥0∞ sum with positive real weight is finite. -/
lemma cellMax_ne_top_of {A : TrialData.TrialArchive} {S : ℝ}
    (h : progW0sq A ≤ ENNReal.ofReal S ^ 2) {i : ℕ} (hi : i ∈ innerStrips) : cellMax (uC A i) ≠ ⊤ := by
  intro htop
  have hle : ENNReal.ofReal (stripC i) * cellMax (uC A i) ^ 2 ≤ progW0sq A :=
    Finset.single_le_sum (f := fun i => ENNReal.ofReal (stripC i) * cellMax (uC A i) ^ 2)
      (fun _ _ => bot_le) hi
  rw [htop, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (by simpa using stripC_pos (innerStrips_lt hi))] at hle
  exact (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (top_le_iff.1 (hle.trans h))

/-- The real form of the premise W[0]: Σ_{inner} c_i M_i² ≤ stored 0², M_i = (max_cells u).toReal. -/
lemma sum_le_stored0 {A : TrialData.TrialArchive} (h : progW0sq A ≤ ENNReal.ofReal (stored 0) ^ 2) :
    ∑ i ∈ innerStrips, stripC i * (cellMax (uC A i)).toReal ^ 2 ≤ stored 0 ^ 2 := by
  have hfin := fun i (hi : i ∈ innerStrips) => cellMax_ne_top_of h hi
  have hS : 0 ≤ stored 0 := by rw [stored_0]; norm_num
  have hterm : ∀ i ∈ innerStrips, ENNReal.ofReal (stripC i) * cellMax (uC A i) ^ 2 ≠ ⊤ := fun i hi =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (hfin i hi))
  have h2 := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) h
  rw [progW0sq, ENNReal.toReal_sum hterm, ENNReal.toReal_pow, ENNReal.toReal_ofReal hS] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i hi => ?_) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (stripC_pos (innerStrips_lt hi)).le, ENNReal.toReal_pow]

/-- On a cell, Σ_j flatVel ≤ (max_cells u).toReal. -/
lemma sum_flatVel_le {A : TrialData.TrialArchive} {i c : ℕ} (hc : c < 49) (hfin : cellMax (uC A i) ≠ ⊤)
    {w : ℂ} (hw : w ∈ cell i c) :
    ∑ j : Fin 6, flatVel (psi A 0 j) w ≤ (cellMax (uC A i)).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hfin,
    ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun j : Fin 6 => flatVel (psi A 0 j) w)
      (fun j _ => Real.sqrt_nonneg _)]
  exact (Finset.sum_le_sum fun j _ => le_cellSup hw).trans (le_cellMax (uC A i) hc)

lemma stepF_nonneg (s : Finset ℕ) {M : ℕ → ℝ} (hM : ∀ i, 0 ≤ M i) {r : ℝ} (hr : 1 < r) :
    0 ≤ stepF s M r := by
  unfold stepF
  have : 0 ≤ r⁻¹ := inv_nonneg.2 (by linarith)
  refine mul_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) this) (Finset.sum_nonneg fun i _ => ?_)
  by_cases h : r ∈ rStrip i
  · rw [Set.indicator_of_mem h]; exact hM i
  · rw [Set.indicator_of_notMem h]

/-- **The a.e. radial majorant of the direct trial velocity.** -/
theorem combU_majorant (A : TrialData.TrialArchive) (hW : progW0sq A ≤ ENNReal.ofReal (stored 0) ^ 2)
    (s : ℂ) (t : ℂ) (ha : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1) :
    ∀ᵐ x ∂(volume.restrict (Annulus.annulus 1600)),
      Real.sqrt (‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2) ≤
        stepF innerStrips (fun i => (cellMax (uC A i)).toReal) (radius x) := by
  filter_upwards [ae_restrict_mem (Annulus.measurableSet_annulus 1600),
    measure_eq_zero_iff_ae_notMem.1 (gridSet_null 1600)] with x hx hg
  obtain ⟨i, hi, c, hc, hcell⟩ := good_cell hx hg
  set w := Complex.log (toC x) with hwdef
  have hrad : 0 < radius x := lt_trans one_pos hx.1
  have hz : toC x ≠ 0 := by rw [← norm_ne_zero_iff, norm_toC]; exact hrad.ne'
  have hexp : Complex.exp w = toC x := Complex.exp_log hz
  have hfin := cellMax_ne_top_of hW hi
  -- the cell point (w or its mirror) and the same flat velocities
  have hsum : ∑ j : Fin 6, flatVel (psi A 0 j) w ≤ (cellMax (uC A i)).toReal := by
    rcases hcell with h | h
    · exact sum_flatVel_le hc hfin h
    · have := sum_flatVel_le hc hfin h
      simpa only [psi, StrainFlat.trial_flatVel_conj] using this
  have hre : w.re ∈ Ioo (bx i) (bx (i + 1)) := by
    rcases hcell with h | h
    · exact h.1
    · simpa using h.1
  have hwre : Real.exp w.re = radius x := by
    rw [hwdef, Complex.log_re, norm_toC, Real.exp_log hrad]
  have hmem : radius x ∈ rStrip i := by
    rw [← hwre]
    exact ⟨Real.exp_le_exp.2 hre.1.le, Real.exp_lt_exp.2 hre.2⟩
  have hnn : ∀ k ∈ innerStrips, 0 ≤ (rStrip k).indicator (fun _ => (cellMax (uC A k)).toReal) (radius x) :=
    fun k _ => Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _
  have hone := Finset.single_le_sum hnn hi
  rw [Set.indicator_of_mem hmem] at hone
  have key := hsum.trans hone
  refine (combU_vel_le A s t ha hz hexp).trans ?_
  calc (Real.sqrt 2)⁻¹ * Real.exp (-w.re) * ∑ j : Fin 6, flatVel (psi A 0 j) w
      = (Real.sqrt 2)⁻¹ * (radius x)⁻¹ * ∑ j : Fin 6, flatVel (psi A 0 j) w := by
        rw [Real.exp_neg, hwre]
    _ ≤ stepF innerStrips (fun i => (cellMax (uC A i)).toReal) (radius x) := by
        unfold stepF
        exact mul_le_mul_of_nonneg_left key
          (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 hrad.le))

/-- **Slot sw0 from the certified weight.** -/
theorem slot_sw0 (A : TrialData.TrialArchive) (hW : progW0sq A ≤ ENNReal.ofReal (stored 0) ^ 2)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1)
    (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0)
    (hm : Measurable φ) {B : ℝ} (hB : ∀ x k, |φ x k| ≤ B) {e : ℝ}
    (hE : ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ e ^ 2) (he : 0 ≤ e) (y : VK.E₁) :
    ‖inner ℂ y (transOpOf (innerSet.indicator φ) (VK.trialU (trialV A) s t))‖ ≤ chainSw 0 * ‖y‖ * e := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0) 0)
  have hmD : Measurable (innerSet.indicator φ) := hm.indicator measurableSet_innerSet
  have ind_le : ∀ x k, |innerSet.indicator φ x k| ≤ B := fun x k => by
    by_cases hx : x ∈ innerSet
    · rw [Set.indicator_of_mem hx]; exact hB x k
    · rw [Set.indicator_of_notMem hx]; simpa using hB0
  set M : ℕ → ℝ := fun i => (cellMax (uC A i)).toReal
  have hM : ∀ i, 0 ≤ M i := fun i => ENNReal.toReal_nonneg
  obtain ⟨hFi, hFle⟩ := radial_bound innerStrips (Finset.filter_subset _ _) M hM
  rw [transOpOf_eq hmD ind_le, trialU_comb A s t]
  refine (Move.Sym.sw0_route_ae (rotKappa 1) φ hφ h1 hmD B ind_le (combU A s t)
    (fun r hr => stepF_nonneg innerStrips hM hr) (combU_majorant A hW s t ha) hFi y).trans ?_
  have hS : 0 ≤ stored 0 := by rw [stored_0]; norm_num
  have hI : Real.sqrt (∫ r in Ioo 1 1600, r * Real.log r * stepF innerStrips M r ^ 2) ≤ chainSw 0 := by
    refine (Real.sqrt_le_sqrt (hFle.trans (sum_le_stored0 hW))).trans ?_
    rw [Real.sqrt_sq hS]
    exact stored_le_weight 0 hS
  have hEs : Real.sqrt (∫ x in Annulus.annulus 1600, Annulus.gradSq φ x) ≤ e := by
    rw [← Real.sqrt_sq he]; exact Real.sqrt_le_sqrt hE
  have hc0 : 0 ≤ chainSw 0 := hS.trans (stored_le_weight 0 hS)
  calc ‖y‖ * (Real.sqrt (∫ x in Annulus.annulus 1600, Annulus.gradSq φ x) *
        Real.sqrt (∫ r in Ioo 1 1600, r * Real.log r * stepF innerStrips M r ^ 2))
      ≤ ‖y‖ * (e * chainSw 0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hEs hI (Real.sqrt_nonneg _) he) (norm_nonneg _)
    _ = chainSw 0 * ‖y‖ * e := by ring

#print axioms slot_sw0

end Karman.Wake.MoveW
