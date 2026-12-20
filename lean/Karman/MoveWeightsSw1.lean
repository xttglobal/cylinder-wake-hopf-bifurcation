import Karman.MoveWeightsSw0

/-!
# Slot sw1 of `move_pair` from the certified weight W[1]

The adjoint (strain) mirror of `MoveWeightsSw0`. From `progW1sq A ≤ stored 1²` (the program's W[1] on the true
cell sups of the Lean adjoint order streams): with M_i = max_cells z (strip i), z = e^{−x}·Σ_j cell sup of
flatStrain, and the step majorant F(r) = 2^{-1/2}r⁻¹M_i,

* D_Z(x) = √(2Σ|sym∇Z₀(x)|²) ≤ 2^{-1/2}e^{−2ξ}Σ_j |a_j| flatStrain Ψ_j(w) at x = e^w (`combZ_strain_le`: linearity
  of the symmetric gradient `symD_comb`, Minkowski `sqrt_strain_comb_le`, one stream `strain_flat_sqrt`),
* e^{−2ξ} = r⁻¹e^{−ξ} ≤ r⁻¹e^{−x_i} on strip i, so D_Z(x) ≤ F(|x|) a.e. on the annulus (`combZ_majorant`),
* ∫_1^{1600} r log r F² ≤ Σ c_i M_i² ≤ W[1]² (`radial_bound`), and `sw1_route_ae` with ‖ι x‖ ≤ ‖x‖/√κ ≤ ‖x‖/0.186
  gives ‖⟨Z, 𝒯(1_D g′)x⟩‖ ≤ chainSw 1 · ‖x‖/0.186 · e whenever ∫_D |∇g′|² ≤ e² (`slot_sw1`).
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate
open Karman.Wake TrialStream JetData Karman.Hermite1D

/-! ## Minkowski for strain matrices and linearity of the symmetric gradient -/

/-- √(2Σ_{i,k}|Σ_j a_j S_j(i,k)|²) ≤ Σ_j |a_j| √(2Σ_{i,k}|S_j(i,k)|²). -/
lemma sqrt_strain_comb_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) (S : ι → Idx → Idx → ℂ) :
    √(2 * ∑ i : Idx, ∑ k : Idx, ‖∑ j ∈ s, a j * S j i k‖ ^ 2) ≤
      ∑ j ∈ s, ‖a j‖ * √(2 * ∑ i : Idx, ∑ k : Idx, ‖S j i k‖ ^ 2) := by
  set V : ι → EuclideanSpace ℂ (Idx × Idx) := fun j => WithLp.toLp 2 (fun p => S j p.1 p.2) with hVdef
  have hV : ∀ j, √(2 * ∑ i : Idx, ∑ k : Idx, ‖S j i k‖ ^ 2) = √2 * ‖V j‖ := fun j => by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    rw [← Fintype.sum_prod_type' (fun i k => ‖S j i k‖ ^ 2)]
  have hcomb : ∑ j ∈ s, a j • V j = WithLp.toLp 2 (fun p : Idx × Idx => ∑ j ∈ s, a j * S j p.1 p.2) := by
    rw [hVdef]
    simp only [← WithLp.toLp_smul, ← WithLp.toLp_sum]
    congr 1
    funext p
    rw [Finset.sum_apply]
    rfl
  have hsum : √(2 * ∑ i : Idx, ∑ k : Idx, ‖∑ j ∈ s, a j * S j i k‖ ^ 2) = √2 * ‖∑ j ∈ s, a j • V j‖ := by
    rw [hcomb, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    rw [← Fintype.sum_prod_type' (fun i k => ‖∑ j ∈ s, a j * S j i k‖ ^ 2)]
  rw [hsum]
  calc √2 * ‖∑ j ∈ s, a j • V j‖ ≤ √2 * ∑ j ∈ s, ‖a j‖ * ‖V j‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun j _ => norm_smul _ _))) (Real.sqrt_nonneg _)
    _ = ∑ j ∈ s, ‖a j‖ * √(2 * ∑ i : Idx, ∑ k : Idx, ‖S j i k‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hV j]; ring

/-- The symmetric gradient of a finite combination of fields differentiable at x. -/
lemma symD_comb {n : ℕ} (a : Fin n → ℂ) (f : Fin n → Field ℂ) {x : Point}
    (hd : ∀ j, DifferentiableAt ℝ (f j) x) (i k : Idx) :
    Move.Sym.symD (fun p q => ∑ j, a j * f j p q) x i k = ∑ j, a j * Move.Sym.symD (f j) x i k := by
  have hF : (fun p q => ∑ j, a j * f j p q) = fun p => ∑ j, a j • f j p := by
    funext p q
    rw [Finset.sum_apply]
    rfl
  have hD : ∀ v m, fderiv ℝ (fun p q => ∑ j, a j * f j p q) x v m = ∑ j, a j * fderiv ℝ (f j) x v m :=
    fun v m => by
      rw [hF, fderiv_fun_sum (A := fun j p => a j • f j p) (fun j _ => (hd j).const_smul (a j)), ContinuousLinearMap.sum_apply,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_fun_const_smul (hd j), ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Move.Sym.symD, partialD, hD]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## The adjoint trial combination, pointwise -/

/-- The adjoint order field j as a function. -/
lemma combZ_val_fun (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ) :
    (combZ A s t).val = fun x k => ∑ j : Fin 6, monoC (star s) t j *
      curlOf (Real.sqrt 2 : ℂ)⁻¹ (liftStream (psi A 1 j) (A.coeff 1 j 0)) x k := by
  funext x k
  rw [combZ, val_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [VK.TestSol.val_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, trialTS,
    dif_pos ⟨by norm_num, j.isLt⟩]
  rfl

/-- **Pointwise bound of the adjoint trial strain by the flat strains of the order streams.** -/
theorem combZ_strain_le (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1) {x : Point} {w : ℂ}
    (hw : Complex.exp w = toC x) (hd : ∀ j : Fin 6, DifferentiableAt ℝ (fderiv ℝ (psi A 1 j)) w) :
    √(2 * ∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val x i k‖ ^ 2) ≤
      (Real.sqrt 2)⁻¹ * Real.exp (-2 * w.re) * ∑ j : Fin 6, flatStrain (psi A 1 j) w := by
  set a : Fin 6 → ℂ := fun j => monoC (star s) t j
  set f : Fin 6 → Field ℂ := fun j => curlOf (Real.sqrt 2 : ℂ)⁻¹ (liftStream (psi A 1 j) (A.coeff 1 j 0))
  have hdf : ∀ j, DifferentiableAt ℝ (f j) x := fun j => by
    have hdx := StrainFlat.differentiableAt_fderiv_liftStream (trial_streamHyp (A.coeff 1 j)) hw (hd j)
    show DifferentiableAt ℝ (curlOf (Real.sqrt 2 : ℂ)⁻¹ (liftStream (psi A 1 j) (A.coeff 1 j 0))) x
    rw [curlOf_eq]
    exact (curlCLM _).differentiableAt.comp x hdx
  have e : ∀ i k, Move.Sym.symD (combZ A s t).val x i k = ∑ j, a j * Move.Sym.symD (f j) x i k :=
    fun i k => by rw [combZ_val_fun]; exact symD_comb a f hdf i k
  have hj : ∀ j, √(2 * ∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (f j) x i k‖ ^ 2) =
      (Real.sqrt 2)⁻¹ * Real.exp (-2 * w.re) * flatStrain (psi A 1 j) w := fun j =>
    StrainFlat.strain_flat_sqrt (trial_streamHyp (A.coeff 1 j)) (rotKappa 1) hw (hd j)
  simp only [e]
  refine (sqrt_strain_comb_le _ a (fun j => Move.Sym.symD (f j) x)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [hj j]
  exact mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_pos _).le) (Real.sqrt_nonneg _))
    (ha j)

/-! ## The certified weight W[1] -/

lemma cellMaxZ_ne_top_of {A : TrialData.TrialArchive} {S : ℝ}
    (h : progW1sq A ≤ ENNReal.ofReal S ^ 2) {i : ℕ} (hi : i ∈ innerStrips) : cellMax (zC A i) ≠ ⊤ := by
  intro htop
  have hle : ENNReal.ofReal (stripC i) * cellMax (zC A i) ^ 2 ≤ progW1sq A :=
    Finset.single_le_sum (f := fun i => ENNReal.ofReal (stripC i) * cellMax (zC A i) ^ 2)
      (fun _ _ => bot_le) hi
  rw [htop, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (by simpa using stripC_pos (innerStrips_lt hi))] at hle
  exact (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (top_le_iff.1 (hle.trans h))

/-- The real form of the premise W[1]: Σ_{inner} c_i M_i² ≤ stored 1², M_i = (max_cells z).toReal. -/
lemma sum_le_stored1 {A : TrialData.TrialArchive} (h : progW1sq A ≤ ENNReal.ofReal (stored 1) ^ 2) :
    ∑ i ∈ innerStrips, stripC i * (cellMax (zC A i)).toReal ^ 2 ≤ stored 1 ^ 2 := by
  have hfin := fun i (hi : i ∈ innerStrips) => cellMaxZ_ne_top_of h hi
  have hS : 0 ≤ stored 1 := by rw [stored_1]; norm_num
  have hterm : ∀ i ∈ innerStrips, ENNReal.ofReal (stripC i) * cellMax (zC A i) ^ 2 ≠ ⊤ := fun i hi =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (hfin i hi))
  have h2 := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) h
  rw [progW1sq, ENNReal.toReal_sum hterm, ENNReal.toReal_pow, ENNReal.toReal_ofReal hS] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i hi => ?_) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (stripC_pos (innerStrips_lt hi)).le, ENNReal.toReal_pow]

/-- On a cell, e^{−x_i} Σ_j flatStrain ≤ (max_cells z).toReal. -/
lemma sum_flatStrain_le {A : TrialData.TrialArchive} {i c : ℕ} (hc : c < 49) (hfin : cellMax (zC A i) ≠ ⊤)
    {w : ℂ} (hw : w ∈ cell i c) :
    Real.exp (-bx i) * ∑ j : Fin 6, flatStrain (psi A 1 j) w ≤ (cellMax (zC A i)).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun j : Fin 6 => flatStrain (psi A 1 j) w)
      (fun j _ => Real.sqrt_nonneg _)]
  have h1 : ENNReal.ofReal (Real.exp (-bx i)) * ∑ j : Fin 6, ENNReal.ofReal (flatStrain (psi A 1 j) w) ≤
      zC A i c :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => le_cellSup hw) zero_le
  exact h1.trans (le_cellMax (zC A i) hc)

/-- **The a.e. radial majorant of the adjoint trial strain.** -/
theorem combZ_majorant (A : TrialData.TrialArchive) (hW : progW1sq A ≤ ENNReal.ofReal (stored 1) ^ 2)
    (s : ℂ) (t : ℂ) (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1) :
    ∀ᵐ x ∂(volume.restrict (Annulus.annulus 1600)),
      Real.sqrt (2 * ∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A s t).val x i k‖ ^ 2) ≤
        stepF innerStrips (fun i => (cellMax (zC A i)).toReal) (radius x) := by
  filter_upwards [ae_restrict_mem (Annulus.measurableSet_annulus 1600),
    measure_eq_zero_iff_ae_notMem.1 (gridSet_null 1600)] with x hx hg
  obtain ⟨i, hi, c, hc, hcell⟩ := good_cell hx hg
  set w := Complex.log (toC x) with hwdef
  have hrad : 0 < radius x := lt_trans one_pos hx.1
  have hz : toC x ≠ 0 := by rw [← norm_ne_zero_iff, norm_toC]; exact hrad.ne'
  have hexp : Complex.exp w = toC x := Complex.exp_log hz
  have hfin := cellMaxZ_ne_top_of hW hi
  have hi536 := innerStrips_lt hi
  have hd : ∀ j : Fin 6, DifferentiableAt ℝ (fderiv ℝ (psi A 1 j)) w := fun j => by
    rcases hcell with h | h
    · exact StrainFlat.differentiableAt_fderiv_trialPsi _ hi536 hc h
    · have := StrainFlat.differentiableAt_fderiv_trialPsi_conj (A.coeff 1 j) hi536 hc h
      rwa [Complex.conj_conj] at this
  have hsum : Real.exp (-bx i) * ∑ j : Fin 6, flatStrain (psi A 1 j) w ≤ (cellMax (zC A i)).toReal := by
    rcases hcell with h | h
    · exact sum_flatStrain_le hc hfin h
    · have := sum_flatStrain_le hc hfin h
      simpa only [psi, StrainFlat.trial_flatStrain_conj] using this
  have hre : w.re ∈ Ioo (bx i) (bx (i + 1)) := by
    rcases hcell with h | h
    · exact h.1
    · simpa using h.1
  have hwre : Real.exp w.re = radius x := by
    rw [hwdef, Complex.log_re, norm_toC, Real.exp_log hrad]
  have hmem : radius x ∈ rStrip i := by
    rw [← hwre]
    exact ⟨Real.exp_le_exp.2 hre.1.le, Real.exp_lt_exp.2 hre.2⟩
  have hnn : ∀ k ∈ innerStrips, 0 ≤ (rStrip k).indicator (fun _ => (cellMax (zC A k)).toReal) (radius x) :=
    fun k _ => Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _
  have hone := Finset.single_le_sum hnn hi
  rw [Set.indicator_of_mem hmem] at hone
  have hS0 : 0 ≤ ∑ j : Fin 6, flatStrain (psi A 1 j) w := Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
  have hex : Real.exp (-w.re) ≤ Real.exp (-bx i) := Real.exp_le_exp.2 (by linarith [hre.1])
  have key : Real.exp (-w.re) * ∑ j : Fin 6, flatStrain (psi A 1 j) w ≤
      ∑ k ∈ innerStrips, (rStrip k).indicator (fun _ => (cellMax (zC A k)).toReal) (radius x) :=
    ((mul_le_mul_of_nonneg_right hex hS0).trans hsum).trans hone
  refine (combZ_strain_le A s t ha hexp hd).trans ?_
  have h2 : Real.exp (-2 * w.re) = (radius x)⁻¹ * Real.exp (-w.re) := by
    rw [← hwre, ← Real.exp_neg, ← Real.exp_add]; ring_nf
  calc (Real.sqrt 2)⁻¹ * Real.exp (-2 * w.re) * ∑ j : Fin 6, flatStrain (psi A 1 j) w
      = (Real.sqrt 2)⁻¹ * (radius x)⁻¹ * (Real.exp (-w.re) * ∑ j : Fin 6, flatStrain (psi A 1 j) w) := by
        rw [h2]; ring
    _ ≤ stepF innerStrips (fun i => (cellMax (zC A i)).toReal) (radius x) := by
        unfold stepF
        exact mul_le_mul_of_nonneg_left key
          (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 hrad.le))

/-- 1/√κ ≤ 1/.186 at κ = `rotKappa 1` (as `inv_sqrt_rot_le` of `MovePairConcrete`). -/
lemma inv_sqrt_rot_le' : 1 / Real.sqrt (rotKappa 1) ≤ 1 / 0.186 := by
  have h := massScale_gt
  unfold massScale at h
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- **Slot sw1 from the certified weight.** -/
theorem slot_sw1 (A : TrialData.TrialArchive) (hW : progW1sq A ≤ ENNReal.ofReal (stored 1) ^ 2)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0)
    (hm : Measurable φ) {B : ℝ} (hB : ∀ x k, |φ x k| ≤ B) {e : ℝ}
    (hE : ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ e ^ 2) (he : 0 ≤ e) (x : VK.E₁) :
    ‖inner ℂ (VK.trialZ (trialV A) s t) (transOpOf (innerSet.indicator φ) x)‖ ≤
      chainSw 1 * ‖x‖ / 0.186 * e := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0) 0)
  have hmD : Measurable (innerSet.indicator φ) := hm.indicator measurableSet_innerSet
  have ind_le : ∀ x k, |innerSet.indicator φ x k| ≤ B := fun x k => by
    by_cases hx : x ∈ innerSet
    · rw [Set.indicator_of_mem hx]; exact hB x k
    · rw [Set.indicator_of_notMem hx]; simpa using hB0
  set M : ℕ → ℝ := fun i => (cellMax (zC A i)).toReal
  have hM : ∀ i, 0 ≤ M i := fun i => ENNReal.toReal_nonneg
  obtain ⟨hFi, hFle⟩ := radial_bound innerStrips (Finset.filter_subset _ _) M hM
  rw [transOpOf_eq hmD ind_le, trialZ_comb A s t]
  refine (Move.Sym.sw1_route_ae (rotKappa 1) φ hφ h1 hmD B ind_le (combZ A s t)
    (fun r hr => stepF_nonneg innerStrips hM hr) (combZ_majorant A hW s t ha) hFi x).trans ?_
  have hS : 0 ≤ stored 1 := by rw [stored_1]; norm_num
  have hI : Real.sqrt (∫ r in Ioo 1 1600, r * Real.log r * stepF innerStrips M r ^ 2) ≤ chainSw 1 := by
    refine (Real.sqrt_le_sqrt (hFle.trans (sum_le_stored1 hW))).trans ?_
    rw [Real.sqrt_sq hS]
    exact stored_le_weight 1 hS
  have hEs : Real.sqrt (∫ x in Annulus.annulus 1600, Annulus.gradSq φ x) ≤ e := by
    rw [← Real.sqrt_sq he]; exact Real.sqrt_le_sqrt hE
  have hc1 : 0 ≤ chainSw 1 := hS.trans (stored_le_weight 1 hS)
  have hx1 : ‖VK.ι (rotKappa 1) x‖ ≤ ‖x‖ / 0.186 := by
    refine (VK.norm_ι_le (rotKappa 1) x).trans ?_
    rw [div_eq_mul_one_div, div_eq_mul_one_div ‖x‖]
    exact mul_le_mul_of_nonneg_left inv_sqrt_rot_le' (norm_nonneg _)
  calc Real.sqrt (∫ x in Annulus.annulus 1600, Annulus.gradSq φ x) *
        Real.sqrt (∫ r in Ioo 1 1600, r * Real.log r * stepF innerStrips M r ^ 2) * ‖VK.ι (rotKappa 1) x‖
      ≤ e * chainSw 1 * (‖x‖ / 0.186) :=
        mul_le_mul (mul_le_mul hEs hI (Real.sqrt_nonneg _) he) hx1 (norm_nonneg _) (mul_nonneg he hc1)
    _ = chainSw 1 * ‖x‖ / 0.186 * e := by ring

#print axioms slot_sw1

end Karman.Wake.MoveW
