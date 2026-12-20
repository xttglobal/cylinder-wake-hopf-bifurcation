import Karman.CentreWire
import Karman.MoveWeights34
import Karman.MoveWeightsSw1
import Karman.JetChain
import Karman.JetColumns

/-!
# The trial clauses `trialCl` from the program's weights W[4], W[5] and the jet norms

`notes/lean/trial-clauses.md`. `jet.py:weights` (fb00dd7, lines 73–112) on the joint run forms, besides W[4]
(`MoveWeights34.progW4sq`: Σ over strips and cells of m², m = Σ_j cell L² of the direct flat velocity),

  W[5]² = Σ_{all strips i} (velocity(1)_i)²,  velocity(1)_i = Σ_j ‖(cell L² of the adjoint flat velocity
  of order j)_{cells c of strip i}‖_{ℓ²}  (jet.py:86–88, 96, 111; `columns.hh:41,68`, the `velocity` field),

and `compare` (jet.py:58–60) asserts W[k] ≤ d['weights'][k] = `JetData.stored k`. `Weight5Certified` is that
comparison for k = 5 on the TRUE quantities of the Lean adjoint order streams (same convention as
`MoveWeights.lean`). With W[4] (`MoveWeights34Certified`, already a premise of `cylinder_wake_rem11`):

* `norm_ι_U_le`, `norm_ι_Z_le`: ‖ι(U 0)‖ ≤ weight 4, ‖ι(Z 0)‖ ≤ weight 5 for every |s| ≤ 1;
* `trialU_ne_zero`, `trialZ_ne_zero`: U 0 ≠ 0, Z 0 ≠ 0 for |s| ≤ 1, from `JetCertified` (norm bounds) and
  `chainLow k > .98` of `JetChainCertified`;
* `trialCl_pencilAt`, `hTrial_of`: the premise `hTrial` of `bandCore'_of_centre`/`cylinder_wake_rem11`.
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate
open Karman.Wake TrialStream JetData

/-- ℓ² over the 49 cells of strip i of the cell L² masses of the adjoint flat velocity of order j. -/
def stripVelZ (A : TrialData.TrialArchive) (i : ℕ) (j : Fin 6) : ℝ≥0∞ :=
  (∑ c ∈ Finset.range 49, cellMass (flatVel (psi A 1 j)) i c ^ 2) ^ (1 / 2 : ℝ)

/-- W[5]² (before the root) of `jet.py:weights`: Σ over all strips of (Σ_j stripVelZ)². -/
def progW5sq (A : TrialData.TrialArchive) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range 536, (∑ j : Fin 6, stripVelZ A i j) ^ 2

/-- **The (b) premise of the adjoint mass weight.** `jet.py:compare` (lines 58–60) on the joint run:
W[5] ≤ `d['weights'][5]` (squared; the program takes the root for k = 5, jet.py:111). Record
`proof/test-jet.txt` line 12. -/
def Weight5Certified (A : TrialData.TrialArchive) : Prop :=
  progW5sq A ≤ ENNReal.ofReal (JetData.stored 5) ^ 2

/-- The flat density of |Z₀|²: |e^w|²|Z₀(e^w)|² ≤ ½(Σ_j flatVel Ψ_{1j}(w))². -/
theorem combZ_flatVel_le (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1) (w : ℂ) :
    Complex.normSq (Complex.exp w) *
        (‖(combZ A s t).val (toC.symm (Complex.exp w)) 0‖ ^ 2 +
          ‖(combZ A s t).val (toC.symm (Complex.exp w)) 1‖ ^ 2) ≤
      (1 / 2) * (∑ j : Fin 6, flatVel (psi A 1 j) w) ^ 2 := by
  set x := toC.symm (Complex.exp w)
  have hx : toC x = Complex.exp w := toC.apply_symm_apply _
  have hz : toC x ≠ 0 := by rw [hx]; exact Complex.exp_ne_zero w
  simp only [combZ_val_fun]
  rw [vel_comb (psi A 1) (fun j => A.coeff 1 j 0) (fun j => trial_streamHyp _) _ _ hz hx.symm, hx]
  have hN : Complex.normSq (Complex.exp w) ≠ 0 := (Complex.normSq_pos.2 (Complex.exp_ne_zero w)).ne'
  have hc : ‖((Real.sqrt 2 : ℂ))⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hc, ← mul_assoc, ← mul_assoc, mul_comm (Complex.normSq _) (1 / 2), mul_assoc (1 / 2),
    mul_inv_cancel₀ hN, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h := sqrt_comb_le Finset.univ (fun j : Fin 6 => monoC (star s) t j)
    (fun j : Fin 6 => dξ (psi A 1 j) w) (fun j : Fin 6 => dθ (psi A 1 j) w)
  have h2 : ∑ j : Fin 6, ‖monoC (star s) t j‖ *
      √(‖dξ (psi A 1 j) w‖ ^ 2 + ‖dθ (psi A 1 j) w‖ ^ 2) ≤ ∑ j : Fin 6, flatVel (psi A 1 j) w :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (Real.sqrt_nonneg _) (ha j)
  have h3 := h.trans h2
  have hnn : 0 ≤ ‖∑ j : Fin 6, monoC (star s) t j * dξ (psi A 1 j) w‖ ^ 2 +
      ‖∑ j : Fin 6, monoC (star s) t j * dθ (psi A 1 j) w‖ ^ 2 := by positivity
  calc _ = (√(‖∑ j : Fin 6, monoC (star s) t j * dξ (psi A 1 j) w‖ ^ 2 +
      ‖∑ j : Fin 6, monoC (star s) t j * dθ (psi A 1 j) w‖ ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2

lemma flatZ_le (A : TrialData.TrialArchive) (s t : ℂ) (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (w : ℂ) :
    ENNReal.ofReal (Complex.normSq (Complex.exp w)) *
        ENNReal.ofReal (‖(combZ A s t).val (toC.symm (Complex.exp w)) 0‖ ^ 2 +
          ‖(combZ A s t).val (toC.symm (Complex.exp w)) 1‖ ^ 2) ≤
      ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 1 j) w) ^ 2) := by
  rw [← ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (combZ_flatVel_le A s t ha w)

/-- Per strip: Σ_c ∫_cell ½(Σ_j flatVel_{1j})² ≤ ½ (Σ_j stripVelZ)² (Minkowski on the sum of the cell
measures). -/
lemma strip_sq_le (A : TrialData.TrialArchive) (i : ℕ) :
    ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c,
        ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 1 j) w) ^ 2) ≤
      ENNReal.ofReal (1 / 2) * (∑ j : Fin 6, stripVelZ A i j) ^ 2 := by
  have hpt : ∀ w, ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 1 j) w) ^ 2) =
      ENNReal.ofReal (1 / 2) * (∑ j : Fin 6, ENNReal.ofReal (flatVel (psi A 1 j) w)) ^ (2 : ℝ) :=
    fun w => by
    rw [ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (p := ∑ j : Fin 6, flatVel (psi A 1 j) w)
        (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun j : Fin 6 => flatVel (psi A 1 j) w)
        (fun j _ => Real.sqrt_nonneg _), ENNReal.rpow_two]
  simp_rw [hpt]
  rw [← lintegral_finsetSum_measure, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_left' ?_ _
  have hM := lintegral_sum_sq_le (∑ c ∈ Finset.range 49, volume.restrict (cell i c)) Finset.univ
    (fun j : Fin 6 => fun w => ENNReal.ofReal (flatVel (psi A 1 j) w))
    (fun j => (measurable_flatVel _).ennreal_ofReal.aemeasurable)
  have hS : ∀ j : Fin 6, (∫⁻ w, ENNReal.ofReal (flatVel (psi A 1 j) w) ^ (2 : ℝ)
      ∂(∑ c ∈ Finset.range 49, volume.restrict (cell i c))) ^ (1 / 2 : ℝ) = stripVelZ A i j := fun j => by
    rw [lintegral_finsetSum_measure, stripVelZ]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [cellMass, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [ENNReal.rpow_two]
    norm_num
  simp only [hS] at hM
  have h2 := ENNReal.rpow_le_rpow hM (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two] at h2
  exact h2

/-- **∫_Ω |Z₀|² dx ≤ W[5]²** (as `progW5sq`). -/
theorem allZ_L2_le (A : TrialData.TrialArchive) (s t : ℂ) (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (‖(combZ A s t).val x 0‖ ^ 2 + ‖(combZ A s t).val x 1‖ ^ 2) ∂dx ≤ progW5sq A := by
  rw [lintegral_dx_eq_halfStrip]
  refine (all_cover_bound _ (fun _ w => ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 1 j) w) ^ 2))
    ?_ ?_ ?_).trans ?_
  · intro i _ c _ w _
    exact flatZ_le A s t ha w
  · intro i _ c _ w _
    simpa only [psi, StrainFlat.trial_flatVel_conj] using flatZ_le A s t ha w
  · intro w hw
    refine le_antisymm ((flatZ_le A s t ha w).trans (le_of_eq ?_)) bot_le
    simp only [psi, flatVel_far _ hw, Finset.sum_const_zero]; simp
  · calc 2 * ∑ i ∈ Finset.range 536, ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c,
          ENNReal.ofReal ((1 / 2) * (∑ j : Fin 6, flatVel (psi A 1 j) w) ^ 2)
        ≤ 2 * (ENNReal.ofReal (1 / 2) * progW5sq A) := by
          refine mul_le_mul_left' ?_ 2
          rw [progW5sq, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => strip_sq_le A i
      _ = progW5sq A := by
          rw [two_mul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

end Karman.Wake.MoveW

namespace Karman.Wake
open MeasureTheory Set Filter Metric JetData
open scoped Topology ENNReal

/-- ‖ι(toVκ u)‖² is the L² integral of |u|². -/
theorem norm_ι_toVκ_sq (u : VK.TestSol (rotKappa 1)) :
    ‖VK.ι (rotKappa 1) (VK.toVκ (rotKappa 1) u)‖ ^ 2 = ∫ x, (‖u.val x 0‖ ^ 2 + ‖u.val x 1‖ ^ 2) ∂dx := by
  rw [VK.ι_toVκ, VK.ι₀_apply, VK.norm_ι₀ₗ_sq]
  simp only [Fin.sum_univ_two]

/-- From a bound on the lintegral of |u|² to a bound on ‖ι(toVκ u)‖. -/
theorem norm_ι_le_of_lintegral (u : VK.TestSol (rotKappa 1)) {S : ℝ} (hS : 0 ≤ S)
    (h : ∫⁻ x, ENNReal.ofReal (‖u.val x 0‖ ^ 2 + ‖u.val x 1‖ ^ 2) ∂dx ≤ ENNReal.ofReal S ^ 2) :
    ‖VK.ι (rotKappa 1) (VK.toVκ (rotKappa 1) u)‖ ≤ S := by
  have hV0 : ∀ x, 0 ≤ ‖u.val x 0‖ ^ 2 + ‖u.val x 1‖ ^ 2 := fun x => by positivity
  have hVc : Continuous fun x => ‖u.val x 0‖ ^ 2 + ‖u.val x 1‖ ^ 2 := by
    have hvc : Continuous u.val := u.lip.continuous
    exact ((continuous_apply 0).comp hvc).norm.pow 2 |>.add (((continuous_apply 1).comp hvc).norm.pow 2)
  have hint : ∫ x, (‖u.val x 0‖ ^ 2 + ‖u.val x 1‖ ^ 2) ∂dx ≤ S ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hV0) hVc.aestronglyMeasurable]
    have := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) h
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hS] at this
  have hsq := norm_ι_toVκ_sq u
  rw [← hsq] at hint
  nlinarith [norm_nonneg (VK.ι (rotKappa 1) (VK.toVκ (rotKappa 1) u))]

/-- `‖monoC s 0 j‖ ≤ 1` for `‖s‖ ≤ 1`. -/
theorem norm_monoC_zero_le {s : ℂ} (hs : ‖s‖ ≤ 1) (j : ℕ) : ‖monoC s 0 j‖ ≤ 1 := by
  refine (norm_monoC_le hs (by simp : ‖(0 : ℂ)‖ ≤ 0) j).trans ?_
  unfold mon
  rw [one_pow, one_mul]
  exact pow_le_one₀ le_rfl zero_le_one

theorem stored_5_nonneg : 0 ≤ stored 5 := by
  have e : weight 5 = stored 5 * up := rfl
  have hu : (0 : ℝ) < up := by norm_num [up]
  have hw := weight_five_nonneg
  rw [e] at hw
  rcases le_or_gt 0 (stored 5) with h | h
  · exact h
  · nlinarith

theorem stored_5_le_weight : stored 5 ≤ weight 5 := MoveW.stored_le_weight 5 stored_5_nonneg

/-- **‖ι(U 0)‖ ≤ weight 4** for ‖s‖ ≤ 1, from W[4] certified. -/
theorem norm_ι_U_le (A : TrialData.TrialArchive) (h34 : MoveW.MoveWeights34Certified A) {s : ℂ}
    (hs : ‖s‖ ≤ 1) : ‖VK.ι (rotKappa 1) (VK.trialU (trialV A) s 0)‖ ≤ chainWeightU := by
  rw [trialU_comb]
  have ha : ∀ j : Fin 6, ‖monoC s 0 j‖ ≤ 1 := fun j => norm_monoC_zero_le hs j
  exact (norm_ι_le_of_lintegral _ MoveW.stored_4_nonneg ((MoveW.all_L2_le A s 0 ha).trans h34.1)).trans
    (MoveW.stored_le_weight 4 MoveW.stored_4_nonneg)

/-- **‖ι(Z 0)‖ ≤ weight 5** for ‖s‖ ≤ 1, from W[5] certified. -/
theorem norm_ι_Z_le (A : TrialData.TrialArchive) (h5 : MoveW.Weight5Certified A) {s : ℂ}
    (hs : ‖s‖ ≤ 1) : ‖VK.ι (rotKappa 1) (VK.trialZ (trialV A) s 0)‖ ≤ chainWeightZ := by
  rw [trialZ_comb]
  have ha : ∀ j : Fin 6, ‖monoC (star s) 0 j‖ ≤ 1 := fun j => norm_monoC_zero_le (by rwa [norm_star]) j
  exact (norm_ι_le_of_lintegral _ stored_5_nonneg ((MoveW.allZ_L2_le A s 0 ha).trans h5)).trans stored_5_le_weight

/-- The order-zero trial polynomial has the three terms of degree (0,0), (1,0), (2,0). -/
theorem sum_monoC_zero {E : Type} [AddCommGroup E] [Module ℂ E] (s : ℂ) (V : ℕ → E) :
    ∑ j ∈ Finset.range 6, monoC s 0 j • V j = V 0 + s • V 1 + s ^ 2 • V 3 := by
  simp [Finset.sum_range_succ, monoC, degree]

/-- Nonzero from the jet norms: ‖V0 + sV1 + s²V3‖ ≥ ‖V0‖ − ‖V1‖ − ‖V3‖ > 0. -/
theorem ne_zero_of_low {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : ℂ} (hs : ‖s‖ ≤ 1)
    (V0 V1 V3 : E) {X a b L : ℝ} (h0 : X ≤ ‖V0‖) (h1 : ‖V1‖ ≤ a) (h3 : ‖V3‖ ≤ b)
    (hL : L = X / 1.0000001 - a * 1.0000001 - b * 1.0000001) (hl : 0.98 < L) :
    V0 + s • V1 + s ^ 2 • V3 ≠ 0 := by
  intro hz
  have ha : 0 ≤ a := (norm_nonneg _).trans h1
  have hb : 0 ≤ b := (norm_nonneg _).trans h3
  have hs2 : ‖s ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hs
  have e1 : ‖s • V1‖ ≤ a := by
    rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans h1
  have e3 : ‖s ^ 2 • V3‖ ≤ b := by
    rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hs2).trans h3
  have hV0 : V0 = -(s • V1 + s ^ 2 • V3) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hz)
  have hn : ‖V0‖ ≤ a + b := by
    rw [hV0, norm_neg]; exact (norm_add_le _ _).trans (add_le_add e1 e3)
  subst hL
  have hX : X ≤ a + b := h0.trans hn
  norm_num at hl
  rcases le_or_gt X 0 with hX0 | hX0
  · nlinarith
  · nlinarith

theorem trialU_ne_zero {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : TrialData.TrialArchive) (em : VK.E₁ →ₗᵢ[ℂ] F) (rT : ℕ → ℕ → F)
    (hJet : JetCertified (trialV A) em rT) (hChain : JetChainCertified) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    VK.trialU (trialV A) s 0 ≠ 0 := by
  obtain ⟨-, hv, hb, -⟩ := hJet
  have h1 := hv 0 (by norm_num) 1 (by simp); have h3 := hv 0 (by norm_num) 3 (by simp); have h0 := hb 0 (by norm_num)
  rw [em.norm_map] at h0 h1 h3
  rw [VK.trialU, sum_monoC_zero]
  exact ne_zero_of_low hs _ _ _ h0 h1 h3 rfl (hChain.2.2.1 0 (by norm_num)).1

theorem trialZ_ne_zero {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : TrialData.TrialArchive) (em : VK.E₁ →ₗᵢ[ℂ] F) (rT : ℕ → ℕ → F)
    (hJet : JetCertified (trialV A) em rT) (hChain : JetChainCertified) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    VK.trialZ (trialV A) s 0 ≠ 0 := by
  obtain ⟨-, hv, hb, -⟩ := hJet
  have h1 := hv 1 le_rfl 1 (by simp); have h3 := hv 1 le_rfl 3 (by simp); have h0 := hb 1 le_rfl
  rw [em.norm_map] at h0 h1 h3
  rw [VK.trialZ, sum_monoC_zero]
  exact ne_zero_of_low (by rwa [norm_star]) _ _ _ h0 h1 h3 rfl (hChain.2.2.1 1 le_rfl).1

/-- **`trialCl` for every pencil with |s| ≤ 1**, s = (z − LC)/H0. -/
theorem trialCl_pencilAt {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : TrialData.TrialArchive) (em : VK.E₁ →ₗᵢ[ℂ] F) (rT : ℕ → ℕ → F)
    (hJet : JetCertified (trialV A) em rT) (hChain : JetChainCertified)
    (h34 : MoveW.MoveWeights34Certified A) (h5 : MoveW.Weight5Certified A)
    (z : ℂ) (Wop : VK.E₁ →L[ℂ] VK.E₁) (hs : ‖(z - LC) / H0‖ ≤ 1) :
    trialCl (VK.pencilAt (trialV A) z Wop) :=
  ⟨trialU_ne_zero A em rT hJet hChain hs, trialZ_ne_zero A em rT hJet hChain hs,
    norm_ι_U_le A h34 hs, norm_ι_Z_le A h5 hs⟩

theorem norm_s_le {z : ℂ} (h : ‖z - LC‖ ≤ 0.02) : ‖(z - LC) / H0‖ ≤ 1 := by
  have e : H0 = ((5764607523034235 / 144115188075855872 : ℚ) : ℝ) := rfl
  have hH : (0.02 : ℝ) < H0 := by rw [e]; norm_num
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [div_le_one (by linarith)]; linarith

/-- **The premise `hTrial` of `bandCore'_of_centre`** (real: λ ∈ (23.4607, 23.4672), |λ − LC| ≤ .005;
frozen: ‖z − l‖ < .0141 with l ∈ J, so ‖z − LC‖ ≤ .0191), from the four certified inputs. -/
theorem hTrial_of {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (TA : TrialData.TrialArchive) (em : VK.E₁ →ₗᵢ[ℂ] F) (rT : ℕ → ℕ → F)
    (hJet : JetCertified (trialV TA) em rT) (hChain : JetChainCertified)
    (h34 : MoveW.MoveWeights34Certified TA) (h5 : MoveW.Weight5Certified TA)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁) :
    (∀ l ∈ J, ∀ᶠ x in 𝓝 l, trialCl (trialPencil TA W x)) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014), trialCl (trialFrozen TA Wf l z)) := by
  constructor
  · intro l hl
    have hO : Ioo (23.4607 : ℝ) 23.4672 ∈ 𝓝 l := Ioo_mem_nhds (J_sub_steady hl).1 (J_sub_steady hl).2
    filter_upwards [hO] with x hx
    show trialCl (VK.pencilAt (trialV TA) (x : ℂ) (W x))
    refine trialCl_pencilAt TA em rT hJet hChain h34 h5 _ _ (norm_s_le ?_)
    have h := abs_sub_LC_of hx
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
  · intro l hl
    have hO : ball (l:ℂ) 0.0141 ∈ 𝓝ˢ (closedBall (l:ℂ) 0.014) :=
      isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball (by norm_num))
    filter_upwards [hO] with z hz
    show trialCl (VK.pencilAt (trialV TA) z (Wf l z))
    refine trialCl_pencilAt TA em rT hJet hChain h34 h5 _ _ (norm_s_le ?_)
    have h := abs_sub_LC_of (J_sub_steady hl)
    have hz' : ‖z - l‖ < 0.0141 := by rw [← dist_eq_norm]; exact mem_ball.1 hz
    have hl' : ‖((l : ℂ) - LC)‖ ≤ 0.005 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact h
    calc ‖z - LC‖ = ‖(z - l) + ((l : ℂ) - LC)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - l‖ + ‖((l : ℂ) - LC)‖ := norm_add_le _ _
      _ ≤ 0.02 := by linarith

end Karman.Wake

#print axioms Karman.Wake.MoveW.allZ_L2_le
#print axioms Karman.Wake.norm_ι_U_le
#print axioms Karman.Wake.norm_ι_Z_le
#print axioms Karman.Wake.trialU_ne_zero
#print axioms Karman.Wake.trialCl_pencilAt
#print axioms Karman.Wake.hTrial_of
