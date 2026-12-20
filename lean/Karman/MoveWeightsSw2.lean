import Karman.MoveWeightsOut
import Karman.MoveWeightsSw1

/-!
# Slot sw2 of `move_pair` from the certified weight W[2]

`notes/lean/moving-weights-spec.md`, "Term-by-term match", sw2. The route `sw2_route` bounds
‖⟨Z, 𝒯(1_D g′)U⟩‖ by (∫_D|∇g′|²)^{1/2} ∫_1^{1600} r √(log r) (∫_θ (D_Z|U|)²(r, θ) dθ)^{1/2} dr. Here:
(1) at x = r e^{iθ} off the grid, D_Z|U| ≤ ½ r⁻³ Zs(w) S(w), w = log r + iθ, Zs = Σ_j flatStrain, S = Σ_j flatVel
(`wZU_pol_le`); (2) Zs·S is even in θ; (3) r = e^ξ; (4) Cauchy–Schwarz on each inner strip;
(5) Tonelli to the cells; (6) per cell ∫(Zs S)² ≤ min(sup Zs² ∫S², sup S² ∫Zs²).
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate
open Karman.Wake TrialStream JetData Karman.Hermite1D

/-- Zs(w) = Σ_j flatStrain of the adjoint order streams; S(w) = Σ_j flatVel of the direct ones. -/
def sumZ (A : TrialData.TrialArchive) (w : ℂ) : ℝ := ∑ j : Fin 6, flatStrain (psi A 1 j) w
def sumS (A : TrialData.TrialArchive) (w : ℂ) : ℝ := ∑ j : Fin 6, flatVel (psi A 0 j) w

lemma sumZ_nonneg (A : TrialData.TrialArchive) (w : ℂ) : 0 ≤ sumZ A w :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
lemma sumS_nonneg (A : TrialData.TrialArchive) (w : ℂ) : 0 ≤ sumS A w :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma sumZ_conj (A : TrialData.TrialArchive) (w : ℂ) : sumZ A (conj w) = sumZ A w := by
  simp only [sumZ, psi, StrainFlat.trial_flatStrain_conj]
lemma sumS_conj (A : TrialData.TrialArchive) (w : ℂ) : sumS A (conj w) = sumS A w := by
  simp only [sumS, psi, StrainFlat.trial_flatVel_conj]

/-- The polar point r e^{iθ} is e^{log r + iθ}. -/
lemma toC_pol_eq_exp {r θ : ℝ} (hr : 0 < r) :
    toC (Annulus.pol r θ) = Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) := by
  rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, Real.exp_log hr]
  apply Complex.ext
  · simp [toC_re, Annulus.pol, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · simp [toC_im, Annulus.pol, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- **Pointwise bound of the sw2 weight in polar variables**, off the polar grid lines. -/
theorem wZU_pol_le (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ)
    (haZ : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (haU : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1)
    {r θ : ℝ} (hr : 1 < r) (hr' : r < 1600) (hθ : θ ∈ Ioo (-π) π) (hp : (r, θ) ∉ polarLines) :
    Move.Sym.wZU (combZ A s t).val (combU A s t').val (Annulus.pol r θ) ≤
      (1 / 2) * r⁻¹ ^ 3 * (sumZ A ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) *
        sumS A ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)) := by
  set w : ℂ := (Real.log r : ℂ) + (θ : ℂ) * Complex.I with hwdef
  have hr0 : 0 < r := lt_trans one_pos hr
  have hx : Annulus.pol r θ ∈ Annulus.annulus 1600 := by
    rw [Annulus.annulus, mem_setOf_eq, Annulus.radius_pol hr0.le]; exact ⟨hr, hr'⟩
  have hexp : Complex.exp w = toC (Annulus.pol r θ) := (toC_pol_eq_exp hr0).symm
  have hlog : Complex.log (toC (Annulus.pol r θ)) = w := by
    rw [← hexp, Complex.log_exp]
    · simpa [hwdef] using hθ.1
    · simpa [hwdef] using hθ.2.le
  have hg : Annulus.pol r θ ∉ gridSet := by
    intro hgs
    apply hp
    rcases hgs with h | h
    · simp only [mem_iUnion, mem_preimage, mem_singleton_iff, Finset.mem_range] at h
      obtain ⟨i, hi, he⟩ := h
      rw [Annulus.radius_pol hr0.le] at he
      exact Or.inl (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ⟨he, mem_univ _⟩)
    · simp only [mem_iUnion, mem_preimage, Finset.mem_range] at h
      obtain ⟨c, hc, he⟩ := h
      rw [arg_toC_pol hr0 ⟨hθ.1, hθ.2.le⟩] at he
      exact Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hc)) ⟨mem_univ _, he⟩)
  obtain ⟨i, hi, c, hc, hcell⟩ := good_cell hx hg
  rw [hlog] at hcell
  have hi' := innerStrips_lt hi
  have hd : ∀ j : Fin 6, DifferentiableAt ℝ (fderiv ℝ (psi A 1 j)) w := fun j => by
    rcases hcell with h | h
    · exact StrainFlat.differentiableAt_fderiv_trialPsi (A.coeff 1 j) hi' hc h
    · have := StrainFlat.differentiableAt_fderiv_trialPsi_conj (A.coeff 1 j) hi' hc h
      rwa [Complex.conj_conj] at this
  have hz : toC (Annulus.pol r θ) ≠ 0 := by rw [← hexp]; exact Complex.exp_ne_zero w
  have hZ := combZ_strain_le A s t haZ hexp hd
  have hU := combU_vel_le A s t' haU hz hexp
  have hre : w.re = Real.log r := by simp [hwdef]
  have e1 : Real.exp (-2 * w.re) = r⁻¹ ^ 2 := by
    rw [hre, show -2 * Real.log r = (2 : ℕ) * (-Real.log r) by push_cast; ring, Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log hr0]
  have e2 : Real.exp (-w.re) = r⁻¹ := by rw [hre, Real.exp_neg, Real.exp_log hr0]
  rw [e1] at hZ; rw [e2] at hU
  unfold Move.Sym.wZU
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  calc _ ≤ ((Real.sqrt 2)⁻¹ * r⁻¹ ^ 2 * sumZ A w) * ((Real.sqrt 2)⁻¹ * r⁻¹ * sumS A w) :=
        mul_le_mul hZ hU (Real.sqrt_nonneg _)
          (mul_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (pow_nonneg (inv_nonneg.2 hr0.le) _))
            (sumZ_nonneg A w))
    _ = (1 / 2) * r⁻¹ ^ 3 * (sumZ A w * sumS A w) := by rw [← hs2]; ring

lemma measurable_flatStrain (Ψ : ℂ → ℂ) : Measurable (flatStrain Ψ) := by
  have hd2 : ∀ a b : ℂ, Measurable (d2 Ψ a b) := fun a b =>
    measurable_fderiv_apply_const ℝ (fun w => fderiv ℝ Ψ w b) a
  have hθ : Measurable (dθ Ψ) := measurable_fderiv_apply_const ℝ Ψ Complex.I
  have hξ : Measurable (dξ Ψ) := measurable_fderiv_apply_const ℝ Ψ 1
  have hE : Measurable (strainE Ψ) := measurable_const.mul ((hd2 _ _).sub hθ)
  have hG : Measurable (strainG Ψ) := ((hd2 _ _).sub (hd2 _ _)).add (measurable_const.mul hξ)
  exact ((hE.norm.pow_const 2).add (hG.norm.pow_const 2)).sqrt

lemma measurable_sumZ (A : TrialData.TrialArchive) : Measurable (sumZ A) :=
  Finset.measurable_sum _ fun j _ => measurable_flatStrain _
lemma measurable_sumS (A : TrialData.TrialArchive) : Measurable (sumS A) :=
  Finset.measurable_sum _ fun j _ => measurable_flatVel _

lemma measurableSet_cell (i c : ℕ) : MeasurableSet (cell i c) :=
  (measurableSet_Ioo.preimage Complex.measurable_re).inter (measurableSet_Ioo.preimage Complex.measurable_im)

/-- ∫_cell (Σ_j f_j)² ≤ (Σ_j cellMass f_j)². -/
lemma cell_sum_sq_le {f : Fin 6 → ℂ → ℝ} (hf : ∀ j, Measurable (f j)) (hf0 : ∀ j w, 0 ≤ f j w) (i c : ℕ) :
    ∫⁻ w in cell i c, ENNReal.ofReal (∑ j, f j w) ^ 2 ≤ (∑ j, cellMass (f j) i c) ^ 2 := by
  have hpt : ∀ w, ENNReal.ofReal (∑ j, f j w) ^ 2 = (∑ j, ENNReal.ofReal (f j w)) ^ (2 : ℝ) := fun w => by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hf0 j w), ENNReal.rpow_two]
  simp_rw [hpt]
  have hM := lintegral_sum_sq_le (volume.restrict (cell i c)) Finset.univ
    (fun j : Fin 6 => fun w => ENNReal.ofReal (f j w)) (fun j => (hf j).ennreal_ofReal.aemeasurable)
  have hm : ∑ j, cellMass (f j) i c = ∑ j : Fin 6, (∫⁻ w in cell i c, ENNReal.ofReal (f j w) ^ (2 : ℝ)) ^
      (1 / 2 : ℝ) := by
    simp only [cellMass, ENNReal.rpow_two]
  rw [hm]
  have h2 := ENNReal.rpow_le_rpow hM (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two] at h2
  exact h2

/-- The strain cell sup and mass sums (before the e^{−x} factor of `zC`, `nC`). -/
def zSup (A : TrialData.TrialArchive) (i c : ℕ) : ℝ≥0∞ := ∑ j : Fin 6, cellSup (flatStrain (psi A 1 j)) i c
def zMass (A : TrialData.TrialArchive) (i c : ℕ) : ℝ≥0∞ := ∑ j : Fin 6, cellMass (flatStrain (psi A 1 j)) i c

/-- **Per cell**: e^{−2x} ∫_cell (Zs S)² ≤ min(u n, z m)². -/
theorem cell_prod_le (A : TrialData.TrialArchive) (i c : ℕ) :
    ENNReal.ofReal (Real.exp (-bx i)) ^ 2 *
        ∫⁻ w in cell i c, ENNReal.ofReal (sumZ A w * sumS A w) ^ 2 ≤
      min (uC A i c * nC A i c) (zC A i c * mC A i c) ^ 2 := by
  have hmc := measurableSet_cell i c
  have hZs : ∀ w ∈ cell i c, ENNReal.ofReal (sumZ A w) ≤ zSup A i c := fun w hw => by
    rw [sumZ, ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (f := fun j : Fin 6 => flatStrain (psi A 1 j) w) (fun j _ => Real.sqrt_nonneg _)]
    exact Finset.sum_le_sum fun j _ => le_cellSup hw
  have hSs : ∀ w ∈ cell i c, ENNReal.ofReal (sumS A w) ≤ uC A i c := fun w hw => by
    rw [sumS, ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (f := fun j : Fin 6 => flatVel (psi A 0 j) w) (fun j _ => Real.sqrt_nonneg _)]
    exact Finset.sum_le_sum fun j _ => le_cellSup hw
  have hsplit : ∀ w, ENNReal.ofReal (sumZ A w * sumS A w) ^ 2 =
      ENNReal.ofReal (sumZ A w) ^ 2 * ENNReal.ofReal (sumS A w) ^ 2 := fun w => by
    rw [ENNReal.ofReal_mul (sumZ_nonneg A w), mul_pow]
  have hmS : Measurable fun w => ENNReal.ofReal (sumS A w) ^ 2 := (measurable_sumS A).ennreal_ofReal.pow_const 2
  have hmZ : Measurable fun w => ENNReal.ofReal (sumZ A w) ^ 2 := (measurable_sumZ A).ennreal_ofReal.pow_const 2
  -- bound with the strain sup
  have b1 : ∫⁻ w in cell i c, ENNReal.ofReal (sumZ A w * sumS A w) ^ 2 ≤ zSup A i c ^ 2 * mC A i c ^ 2 := by
    calc _ ≤ ∫⁻ w in cell i c, zSup A i c ^ 2 * ENNReal.ofReal (sumS A w) ^ 2 := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hmc] with w hw
          rw [hsplit]; exact mul_le_mul_right' (pow_le_pow_left' (hZs w hw) 2) _
      _ = zSup A i c ^ 2 * ∫⁻ w in cell i c, ENNReal.ofReal (sumS A w) ^ 2 := lintegral_const_mul _ hmS
      _ ≤ zSup A i c ^ 2 * mC A i c ^ 2 := mul_le_mul_left'
          (cell_sum_sq_le (fun j => measurable_flatVel _) (fun j w => Real.sqrt_nonneg _) i c) _
  have b2 : ∫⁻ w in cell i c, ENNReal.ofReal (sumZ A w * sumS A w) ^ 2 ≤ uC A i c ^ 2 * zMass A i c ^ 2 := by
    calc _ ≤ ∫⁻ w in cell i c, uC A i c ^ 2 * ENNReal.ofReal (sumZ A w) ^ 2 := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hmc] with w hw
          rw [hsplit, mul_comm]; exact mul_le_mul_right' (pow_le_pow_left' (hSs w hw) 2) _
      _ = uC A i c ^ 2 * ∫⁻ w in cell i c, ENNReal.ofReal (sumZ A w) ^ 2 := lintegral_const_mul _ hmZ
      _ ≤ uC A i c ^ 2 * zMass A i c ^ 2 := mul_le_mul_left'
          (cell_sum_sq_le (fun j => measurable_flatStrain _) (fun j w => Real.sqrt_nonneg _) i c) _
  set q := ENNReal.ofReal (Real.exp (-bx i))
  have hz : zC A i c = q * zSup A i c := rfl
  have hn : nC A i c = q * zMass A i c := rfl
  have hmin : min (uC A i c * nC A i c) (zC A i c * mC A i c) ^ 2 =
      min ((uC A i c * nC A i c) ^ 2) ((zC A i c * mC A i c) ^ 2) :=
    (pow_left_mono 2).map_min
  rw [hmin]
  refine le_min ?_ ?_
  · calc q ^ 2 * _ ≤ q ^ 2 * (uC A i c ^ 2 * zMass A i c ^ 2) := mul_le_mul_left' b2 _
      _ = (uC A i c * nC A i c) ^ 2 := by rw [hn]; ring
  · calc q ^ 2 * _ ≤ q ^ 2 * (zSup A i c ^ 2 * mC A i c ^ 2) := mul_le_mul_left' b1 _
      _ = (zC A i c * mC A i c) ^ 2 := by rw [hz]; ring

/-- **Tonelli on a cell.** ∫_cell G = ∫_{ξ ∈ strip} ∫_{θ ∈ angular cell} G(ξ + iθ). -/
theorem cell_iter (G : ℂ → ℝ≥0∞) (hG : Measurable G) (i c : ℕ) :
    ∫⁻ w in cell i c, G w = ∫⁻ ξ in Ioo (bx i) (bx (i + 1)),
      ∫⁻ θ in Ioo (θk c) (θk (c + 1)), G ((ξ : ℂ) + (θ : ℂ) * Complex.I) := by
  have hpre : cell i c = Complex.measurableEquivRealProd ⁻¹' (Ioo (bx i) (bx (i + 1)) ×ˢ Ioo (θk c) (θk (c + 1))) := by
    ext w; simp [cell, Complex.measurableEquivRealProd]
  set F : ℝ × ℝ → ℝ≥0∞ := fun p => G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hF : Measurable F := hG.comp (by fun_prop)
  have hGF : ∀ w, G w = F (Complex.measurableEquivRealProd w) := fun w => by
    simp [F, Complex.measurableEquivRealProd, Complex.re_add_im]
  have hL : ∫⁻ w in cell i c, G w = ∫⁻ w in cell i c, F (Complex.measurableEquivRealProd w) :=
    lintegral_congr fun w => hGF w
  rw [hL, hpre, Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) F, Measure.volume_eq_prod, setLIntegral_prod _ hF.aemeasurable]

#print axioms cell_prod_le
#print axioms cell_iter

/-! ## Evenness in θ, the radial integral, substitution r = e^ξ, strips -/

/-- K(ξ) = ∫_{0<θ<π} (Zs S)²(ξ + iθ). -/
def Kθ (A : TrialData.TrialArchive) (ξ : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sumZ A ((ξ : ℂ) + (θ : ℂ) * Complex.I) *
    sumS A ((ξ : ℂ) + (θ : ℂ) * Complex.I)) ^ 2

lemma theta_even (A : TrialData.TrialArchive) (ξ : ℝ) :
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (sumZ A ((ξ : ℂ) + (θ : ℂ) * Complex.I) *
      sumS A ((ξ : ℂ) + (θ : ℂ) * Complex.I)) ^ 2 = 2 * Kθ A ξ := by
  set f : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal (sumZ A ((ξ : ℂ) + (θ : ℂ) * Complex.I) *
      sumS A ((ξ : ℂ) + (θ : ℂ) * Complex.I)) ^ 2 with hf
  have hev : ∀ θ, f (-θ) = f θ := fun θ => by
    have h : (ξ : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I = conj ((ξ : ℂ) + (θ : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    simp only [hf, h, sumZ_conj, sumS_conj]
  have hpre : (fun θ : ℝ => -θ) ⁻¹' Ioo 0 π = Ioo (-π) 0 := by
    ext θ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hneg : ∫⁻ θ in Ioo (-π) 0, f θ = ∫⁻ θ in Ioo 0 π, f θ := by
    rw [← hpre]
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioo 0 π)
    rw [← this]
    exact lintegral_congr fun θ => (hev θ).symm
  rw [← Ioc_union_Ioo_eq_Ioo (by linarith [pi_pos] : -π ≤ 0) pi_pos,
    lintegral_union measurableSet_Ioo (Set.disjoint_left.2 fun θ h1 h2 => by linarith [h1.2, h2.1]), setLIntegral_congr Ioo_ae_eq_Ioc.symm, hneg,
    Kθ, two_mul]

/-- The θ-integral of the sw2 weight at radius r, off the knot radii. -/
theorem inner_theta_le (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ)
    (haZ : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (haU : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1)
    {r : ℝ} (hr : 1 < r) (hr' : r < 1600) (hknot : ∀ i < 537, r ≠ Real.exp (bx i)) :
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (Move.Sym.wZU (combZ A s t).val (combU A s t').val
        (Annulus.pol r θ)) ^ 2 ≤ ENNReal.ofReal ((1 / 2) * r⁻¹ ^ 3) ^ 2 * (2 * Kθ A (Real.log r)) := by
  have hr0 : 0 < r := lt_trans one_pos hr
  have hc0 : 0 ≤ (1 / 2) * r⁻¹ ^ 3 := mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.2 hr0.le) 3)
  rw [← theta_even, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  set E : Set ℝ := ⋃ c ∈ Finset.range 50, ({θk c, -θk c} : Set ℝ)
  have hfin : volume E = 0 :=
    ((Finset.range 50).finite_toSet.biUnion fun c _ => toFinite ({θk c, -θk c} : Set ℝ)).measure_zero _
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hfin)] with θ hθ hθn
  have hp : (r, θ) ∉ polarLines := by
    rintro (h | h)
    · simp only [mem_iUnion, mem_prod, mem_singleton_iff, Finset.mem_range, mem_univ, and_true] at h
      obtain ⟨i, hi, he⟩ := h
      exact hknot i hi he
    · apply hθn
      simp only [mem_iUnion, mem_prod, mem_univ, true_and, Finset.mem_range] at h
      simpa [E] using h
  rw [← mul_pow, ← ENNReal.ofReal_mul hc0]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (wZU_pol_le A s t t' haZ haU hr hr' hθ hp)) 2

/-- The radial integrand of `sw2_route`, bounded a.e. by (√2)⁻¹ r⁻² √(log r) K(log r)^{1/2}. -/
theorem radial_sw2 (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ)
    (haZ : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (haU : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1) :
    ∫⁻ r in Ioo 1 1600, ENNReal.ofReal r * (ENNReal.ofReal (√(Real.log r)) *
      (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (Move.Sym.wZU (combZ A s t).val (combU A s t').val
        (Annulus.pol r θ)) ^ 2) ^ (1 / 2 : ℝ)) ≤
    ∫⁻ r in Ioo 1 1600, ENNReal.ofReal ((Real.sqrt 2)⁻¹ * r⁻¹ ^ 2 * √(Real.log r)) *
      Kθ A (Real.log r) ^ (1 / 2 : ℝ) := by
  set E : Set ℝ := ⋃ i ∈ Finset.range 537, ({Real.exp (bx i)} : Set ℝ)
  have hfin : volume E = 0 :=
    ((Finset.range 537).finite_toSet.biUnion fun i _ => toFinite ({Real.exp (bx i)} : Set ℝ)).measure_zero _
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hfin)] with r hr hrn
  have hknot : ∀ i < 537, r ≠ Real.exp (bx i) := fun i hi he =>
    hrn (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) (mem_singleton_iff.2 he))
  have hr0 : 0 < r := lt_trans one_pos hr.1
  have hc0 : 0 ≤ (1 / 2) * r⁻¹ ^ 3 := mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.2 hr0.le) 3)
  have hI := inner_theta_le A s t t' haZ haU hr.1 hr.2 hknot
  have h2 : ENNReal.ofReal ((1 / 2) * r⁻¹ ^ 3) ^ 2 * (2 * Kθ A (Real.log r)) =
      ENNReal.ofReal (2 * ((1 / 2) * r⁻¹ ^ 3) ^ 2) * Kθ A (Real.log r) := by
    rw [ENNReal.ofReal_mul (p := 2) (q := ((1 / 2) * r⁻¹ ^ 3) ^ 2) (by norm_num), ENNReal.ofReal_pow hc0,
      ENNReal.ofReal_ofNat]; ring
  rw [h2] at hI
  have hroot := ENNReal.rpow_le_rpow hI (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq hc0] at hroot
  have hs : Real.sqrt 2 * ((1 / 2) * r⁻¹ ^ 3) = (Real.sqrt 2)⁻¹ * r⁻¹ ^ 3 := by
    have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; linarith [h22]
  rw [hs] at hroot
  calc ENNReal.ofReal r * (ENNReal.ofReal (√(Real.log r)) * _)
      ≤ ENNReal.ofReal r * (ENNReal.ofReal (√(Real.log r)) *
          (ENNReal.ofReal ((Real.sqrt 2)⁻¹ * r⁻¹ ^ 3) * Kθ A (Real.log r) ^ (1 / 2 : ℝ))) :=
        mul_le_mul_left' (mul_le_mul_left' hroot _) _
    _ = ENNReal.ofReal ((Real.sqrt 2)⁻¹ * r⁻¹ ^ 2 * √(Real.log r)) * Kθ A (Real.log r) ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hr0.le,
          ← ENNReal.ofReal_mul (mul_nonneg hr0.le (Real.sqrt_nonneg _))]
        congr 2
        field_simp

/-- Substitution r = e^ξ on (1, 1600). -/
lemma subst_exp (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioo 1 1600, f r = ∫⁻ ξ in Ioo 0 (Real.log 1600), ENNReal.ofReal (Real.exp ξ) * f (Real.exp ξ) := by
  have him : Real.exp '' Ioo 0 (Real.log 1600) = Ioo 1 1600 := by
    rw [Real.image_exp_Ioo, Real.exp_zero, Real.exp_log (by norm_num)]
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  exact lintegral_congr fun x => by rw [abs_of_pos (Real.exp_pos x)]

lemma measurable_Kθ (A : TrialData.TrialArchive) (a b : ℝ) :
    Measurable fun ξ : ℝ => ∫⁻ θ in Ioo a b, ENNReal.ofReal (sumZ A ((ξ : ℂ) + (θ : ℂ) * Complex.I) *
      sumS A ((ξ : ℂ) + (θ : ℂ) * Complex.I)) ^ 2 := by
  have hG : Measurable fun w : ℂ => ENNReal.ofReal (sumZ A w * sumS A w) ^ 2 :=
    ((measurable_sumZ A).mul (measurable_sumS A)).ennreal_ofReal.pow_const 2
  exact (hG.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).lintegral_prod_right'

/-- ∫_{strip} K ≤ Σ_c ∫_{cell} (Zs S)². -/
lemma strip_K_le (A : TrialData.TrialArchive) (i : ℕ) :
    ∫⁻ ξ in Ioo (bx i) (bx (i + 1)), Kθ A ξ ≤
      ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c, ENNReal.ofReal (sumZ A w * sumS A w) ^ 2 := by
  set G : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (sumZ A w * sumS A w) ^ 2
  have hG : Measurable G := ((measurable_sumZ A).mul (measurable_sumS A)).ennreal_ofReal.pow_const 2
  set E : Set ℝ := ⋃ c ∈ Finset.range 50, ({θk c} : Set ℝ)
  have hfin : volume E = 0 :=
    ((Finset.range 50).finite_toSet.biUnion fun c _ => toFinite ({θk c} : Set ℝ)).measure_zero _
  have hθ : ∀ ξ : ℝ, Kθ A ξ ≤ ∑ c ∈ Finset.range 49,
      ∫⁻ θ in Ioo (θk c) (θk (c + 1)), G ((ξ : ℂ) + (θ : ℂ) * Complex.I) := fun ξ => by
    have hsub : Ioo 0 π ≤ᵐ[volume] ⋃ c ∈ Finset.range 49, Ioo (θk c) (θk (c + 1)) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfin] with θ hθn hθ
      obtain ⟨c, hc, hIc⟩ := exists_cell (t := θk) (n := 49) (by norm_num)
        (⟨by rw [θk_zero]; exact hθ.1.le, by rw [θk_last]; exact hθ.2.le⟩ : θ ∈ Icc (θk 0) (θk 49))
      have hne : ∀ c < 50, θ ≠ θk c := fun c hc he =>
        hθn (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hc)) (mem_singleton_iff.2 he))
      exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hc))
        ⟨lt_of_le_of_ne hIc.1 (hne c (by omega)).symm, lt_of_le_of_ne hIc.2 (hne (c + 1) (by omega))⟩
    exact (lintegral_mono_set' hsub).trans (setLIntegral_biUnion_le _ _ _ _)
  calc ∫⁻ ξ in Ioo (bx i) (bx (i + 1)), Kθ A ξ
      ≤ ∫⁻ ξ in Ioo (bx i) (bx (i + 1)), ∑ c ∈ Finset.range 49,
          ∫⁻ θ in Ioo (θk c) (θk (c + 1)), G ((ξ : ℂ) + (θ : ℂ) * Complex.I) := lintegral_mono fun ξ => hθ ξ
    _ = ∑ c ∈ Finset.range 49, ∫⁻ ξ in Ioo (bx i) (bx (i + 1)),
          ∫⁻ θ in Ioo (θk c) (θk (c + 1)), G ((ξ : ℂ) + (θ : ℂ) * Complex.I) :=
        lintegral_finset_sum _ fun c _ => measurable_Kθ A _ _
    _ = _ := Finset.sum_congr rfl fun c _ => (cell_iter G hG i c).symm

/-- **Per strip** (Cauchy–Schwarz): ∫_{x<ξ<y} (√2)⁻¹ √ξ e^{−ξ} K(ξ)^{1/2} ≤ √c (Σ_c min²)^{1/2}. -/
theorem strip_le (A : TrialData.TrialArchive) {i : ℕ} (hi : i < 536) :
    ∫⁻ ξ in Ioo (bx i) (bx (i + 1)), ENNReal.ofReal ((Real.sqrt 2)⁻¹ * √ξ) *
        (ENNReal.ofReal (Real.exp (-ξ)) * Kθ A ξ ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (Real.sqrt (stripC i)) *
        (∑ c ∈ Finset.range 49, min (uC A i c * nC A i c) (zC A i c * mC A i c) ^ 2) ^ (1 / 2 : ℝ) := by
  set x := bx i
  set y := bx (i + 1)
  have hxy : x < y := bx_strict i hi
  have hx0 : 0 ≤ x := by
    have := t_mono bx_strict (Nat.zero_le i) (by omega : i ≤ 536); rwa [bx_zero] at this
  have hf : AEMeasurable (fun ξ : ℝ => ENNReal.ofReal ((Real.sqrt 2)⁻¹ * √ξ))
      (volume.restrict (Ioo x y)) := (by fun_prop : Measurable fun ξ : ℝ => (Real.sqrt 2)⁻¹ * √ξ).ennreal_ofReal.aemeasurable
  have hg : AEMeasurable (fun ξ : ℝ => ENNReal.ofReal (Real.exp (-ξ)) * Kθ A ξ ^ (1 / 2 : ℝ))
      (volume.restrict (Ioo x y)) :=
    ((by fun_prop : Measurable fun ξ : ℝ => Real.exp (-ξ)).ennreal_ofReal.mul
      ((measurable_Kθ A 0 π).pow_const _)).aemeasurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo x y)) Real.HolderConjugate.two_two hf hg
  refine (le_of_eq_of_le (by rfl) hH).trans ?_
  have hA : ∫⁻ ξ in Ioo x y, ENNReal.ofReal ((Real.sqrt 2)⁻¹ * √ξ) ^ (2 : ℝ) ≤ ENNReal.ofReal (stripC i) := by
    calc _ ≤ ∫⁻ ξ in Ioo x y, ENNReal.ofReal (y / 2) := by
          refine setLIntegral_mono measurable_const fun ξ hξ => ?_
          rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (hx0.trans hξ.1.le)]
          linarith [hξ.2]
      _ = ENNReal.ofReal (stripC i) := by
          rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith), stripC]
          congr 1; ring
  have hB : ∫⁻ ξ in Ioo x y, (ENNReal.ofReal (Real.exp (-ξ)) * Kθ A ξ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
      ∑ c ∈ Finset.range 49, min (uC A i c * nC A i c) (zC A i c * mC A i c) ^ 2 := by
    calc _ ≤ ∫⁻ ξ in Ioo x y, ENNReal.ofReal (Real.exp (-x)) ^ 2 * Kθ A ξ := by
          refine setLIntegral_mono' measurableSet_Ioo fun ξ hξ => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two]
          exact mul_le_mul_right' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.2 (by linarith [hξ.1]))) 2) _
      _ = ENNReal.ofReal (Real.exp (-x)) ^ 2 * ∫⁻ ξ in Ioo x y, Kθ A ξ :=
          lintegral_const_mul _ (measurable_Kθ A 0 π)
      _ ≤ ENNReal.ofReal (Real.exp (-x)) ^ 2 *
            ∑ c ∈ Finset.range 49, ∫⁻ w in cell i c, ENNReal.ofReal (sumZ A w * sumS A w) ^ 2 :=
          mul_le_mul_left' (strip_K_le A i) _
      _ ≤ _ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => cell_prod_le A i c
  have hc0 : 0 ≤ stripC i := by
    rw [stripC]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  rw [show ENNReal.ofReal (Real.sqrt (stripC i)) = ENNReal.ofReal (stripC i) ^ (1 / 2 : ℝ) by
    rw [ENNReal.ofReal_rpow_of_nonneg hc0 (by norm_num), Real.sqrt_eq_rpow]]
  norm_num only [one_div] at hA hB ⊢
  exact mul_le_mul' (ENNReal.rpow_le_rpow hA (by norm_num)) (ENNReal.rpow_le_rpow hB (by norm_num))

/-- The ξ-integral over (0, log 1600) is at most `progW2`. -/
theorem xi_integral_le (A : TrialData.TrialArchive) :
    ∫⁻ ξ in Ioo 0 (Real.log 1600), ENNReal.ofReal ((Real.sqrt 2)⁻¹ * √ξ) *
      (ENNReal.ofReal (Real.exp (-ξ)) * Kθ A ξ ^ (1 / 2 : ℝ)) ≤ progW2 A := by
  set E : Set ℝ := ⋃ i ∈ Finset.range 537, ({bx i} : Set ℝ)
  have hfin : volume E = 0 :=
    ((Finset.range 537).finite_toSet.biUnion fun i _ => toFinite ({bx i} : Set ℝ)).measure_zero _
  have hsub : Ioo 0 (Real.log 1600) ≤ᵐ[volume] ⋃ i ∈ innerStrips, Ioo (bx i) (bx (i + 1)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfin] with ξ hξn hξ
    obtain ⟨i, hi, hIi⟩ := exists_cell (t := bx) (n := 536) (y := ξ) (by norm_num)
      ⟨by rw [bx_zero]; exact hξ.1.le, (hξ.2.trans (log_1600_lt.trans_le bx_536_ge)).le⟩
    have hne : ∀ i < 537, ξ ≠ bx i := fun i hi he =>
      hξn (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) (mem_singleton_iff.2 he))
    have hin : i ∈ innerStrips := Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, (hIi.1.trans hξ.2.le)⟩
    exact mem_biUnion (Finset.mem_coe.2 hin)
      ⟨lt_of_le_of_ne hIi.1 (hne i (by omega)).symm, lt_of_le_of_ne hIi.2 (hne (i + 1) (by omega))⟩
  refine (lintegral_mono_set' hsub).trans ((setLIntegral_biUnion_le _ _ _ _).trans ?_)
  rw [progW2]
  exact Finset.sum_le_sum fun i hi => strip_le A (innerStrips_lt hi)

/-- The radial integral of `sw2_route` is at most `progW2`. -/
theorem radial_sw2_le (A : TrialData.TrialArchive) (s : ℂ) (t t' : ℂ)
    (haZ : ∀ j : Fin 6, ‖monoC (star s) t j‖ ≤ 1)
    (haU : ∀ j : Fin 6, ‖monoC s t' j‖ ≤ 1) :
    ∫⁻ r in Ioo 1 1600, ENNReal.ofReal r * (ENNReal.ofReal (√(Real.log r)) *
      (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (Move.Sym.wZU (combZ A s t).val (combU A s t').val
        (Annulus.pol r θ)) ^ 2) ^ (1 / 2 : ℝ)) ≤ progW2 A := by
  refine (radial_sw2 A s t t' haZ haU).trans ?_
  rw [subst_exp]
  refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioo fun ξ _ => ?_) (xi_integral_le A)
  rw [Real.log_exp, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos ξ).le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.exp_neg]
  have hne : Real.exp ξ ≠ 0 := (Real.exp_pos ξ).ne'
  field_simp

/-- **Slot sw2 of `move_pair` from the certified W[2].** -/
theorem slot_sw2 (A : TrialData.TrialArchive) (hW : progW2 A ≤ ENNReal.ofReal (stored 2))
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (s : ℂ) (t : ℂ)
    (haZ : ∀ j : Fin 6, ‖monoC (star s) (star t) j‖ ≤ 1)
    (haU : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1)
    (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0)
    (hm : Measurable φ) {B : ℝ} (hB : ∀ x k, |φ x k| ≤ B) {e : ℝ}
    (hE : ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ e ^ 2) (he : 0 ≤ e) :
    ‖inner ℂ (VK.trialZ (trialV A) s (star t))
      (transOpOf (innerSet.indicator φ) (VK.trialU (trialV A) s t))‖ ≤ chainSw 2 * e := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0) 0)
  have hmD : Measurable (innerSet.indicator φ) := hm.indicator measurableSet_innerSet
  have ind_le : ∀ x k, |innerSet.indicator φ x k| ≤ B := fun x k => by
    by_cases hx : x ∈ innerSet
    · rw [Set.indicator_of_mem hx]; exact hB x k
    · rw [Set.indicator_of_notMem hx]; simpa using hB0
  have hS : 0 ≤ stored 2 := by rw [stored_2]; norm_num
  have hc2 : 0 ≤ chainSw 2 := hS.trans (stored_le_weight 2 hS)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc2 he), transOpOf_eq hmD ind_le,
    trialZ_comb A s (star t), trialU_comb A s t]
  refine (Move.Sym.sw2_route (rotKappa 1) φ hφ h1 hmD B ind_le (combZ A s (star t)) (combU A s t)).trans ?_
  have hG : ∫⁻ x in Annulus.annulus 1600, ENNReal.ofReal (Annulus.gradSq φ x) =
      ENNReal.ofReal (∫ x in Annulus.annulus 1600, Annulus.gradSq φ x) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => Annulus.gradSq_nonneg x)
      Annulus.measurable_gradSq.aestronglyMeasurable, ENNReal.ofReal_toReal (Annulus.E_ne_top hφ _)]
  have hG' : (∫⁻ x in Annulus.annulus 1600, ENNReal.ofReal (Annulus.gradSq φ x)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal e := by
    rw [hG, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => Annulus.gradSq_nonneg x) (by norm_num),
      ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_sq he]; exact Real.sqrt_le_sqrt hE
  have hR := radial_sw2_le A s (star t) t haZ haU
  calc _ ≤ ENNReal.ofReal e * ENNReal.ofReal (chainSw 2) :=
        mul_le_mul' hG' (hR.trans (hW.trans (ENNReal.ofReal_le_ofReal (stored_le_weight 2 hS))))
    _ = ENNReal.ofReal (chainSw 2 * e) := by rw [← ENNReal.ofReal_mul he, mul_comm]

#print axioms slot_sw2

#print axioms strip_le

#print axioms wZU_pol_le

end Karman.Wake.MoveW
