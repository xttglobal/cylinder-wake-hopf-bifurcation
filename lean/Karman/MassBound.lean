import Karman.CompressionCells
import Karman.StreamMass

/-! # `hMass` from the certified mass integral

`notes/lean/compressed-trials-spec.md`, "Helper finding: the certified mass integral". In
`proof/modes.py:compression()` (fb00dd7), branch `k == 4` of the kernel `modes.cpp:compression` encloses, for
side 0 (the primal compressed archive, order '00'), on every cell of the trial mesh with `θ ∈ (0, π)`, the
integral of `|Ψ_ξ|² + |Ψ_θ|²` (no weight, no shift, no ½), `Ψ = trialPsi (xc (C.coeff 0 0))`; the program
asserts `1.803² < a ≤ b < 1.804²` for its lower and upper sums `a`, `b`.

* `progMass2 x = ∫_{(0, ξL) × (0, π)} |Ψ_ξ|² + |Ψ_θ|²`, `Ψ = trialPsi x`;
  `cellMassSum x` the same as a sum of cell-polynomial integrals (`progMass2_eq_cellMassSum`).
* `norm_ι_trial_sq`: `‖ι (toVκ (streamField (trialPsi x) …))‖² = progMass2 x` (from `norm_ι_streamField_sq`, the
  cut at `ξL` and the even reduction to `θ ∈ (0, π)`, which absorbs the `½`).
* `hMass_of_progMass2`, `hMass_of_cellMassSum`: the (b) premise `1.803² < · < 1.804²` on the integral gives
  `hMass` of `cylinder_wake` for `realP = trialPencil A W`, `C₀ = C0 C`.
-/

noncomputable section
namespace Karman.Wake
namespace Compression
open MeasureTheory Set Filter TrialData TrialStream
open scoped ComplexConjugate Real

/-- The density of the mass integral at `p = (ξ, θ)`: `|Ψ_ξ|² + |Ψ_θ|²`. -/
def progMassDensity (Ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖dξ Ψ (p.1 + p.2 * Complex.I)‖ ^ 2 + ‖dθ Ψ (p.1 + p.2 * Complex.I)‖ ^ 2

/-- The certified mass integral of the stream vector `x`, over `0 < ξ < ξL`, `0 < θ < π`. -/
def progMass2 (x : ℕ → ℂ) : ℝ :=
  ∫ p in Ioo 0 ξL ×ˢ Ioo 0 π, progMassDensity (trialPsi x) p

/-- The kernel's mass density on cell `(i, j)`: `|P_ξ|² + |P_θ|²`. -/
def cellMassDensity (x : ℕ → ℂ) (i j : ℕ) (p : ℝ × ℝ) : ℝ :=
  ‖cellPoly x i j 1 0 p.1 p.2‖ ^ 2 + ‖cellPoly x i j 0 1 p.1 p.2‖ ^ 2

/-- The sum over the trial mesh of the cell integrals of the mass density. -/
def cellMassSum (x : ℕ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range 536, ∑ j ∈ Finset.range 49, ∫ p in cellRect i j, cellMassDensity x i j p

lemma massDensity_self (Ψ : ℂ → ℂ) (w : ℂ) :
    massDensity Ψ Ψ w = ((‖dξ Ψ w‖ ^ 2 + ‖dθ Ψ w‖ ^ 2 : ℝ) : ℂ) := by
  simp only [massDensity, Complex.conj_mul']
  push_cast; ring

lemma measurable_massDensity (Ψ : ℂ → ℂ) : Measurable (massDensity Ψ Ψ) := by
  have hξ : Measurable (dξ Ψ) := measurable_fderiv_apply_const ℝ Ψ 1
  have hθ : Measurable (dθ Ψ) := measurable_fderiv_apply_const ℝ Ψ Complex.I
  have hc : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
  exact ((hc.comp hξ).mul hξ).add ((hc.comp hθ).mul hθ)

lemma massDensity_bound {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξ₀ : ℝ} (h : StreamHyp Ψ c₀ ξ₀) :
    ∃ C, ∀ w, ‖massDensity Ψ Ψ w‖ ≤ C := by
  obtain ⟨M, hM⟩ := h.bound
  have hd : ∀ u w : ℂ, ‖u‖ = 1 → ‖fderiv ℝ Ψ w u‖ ≤ M := fun u w hu =>
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [hu, mul_one]; exact hM w)
  refine ⟨M * M + M * M, fun w => ?_⟩
  exact (norm_add_le _ _).trans (add_le_add
    (norm_conj_mul_le (hd 1 w (by simp)) (hd 1 w (by simp)))
    (norm_conj_mul_le (hd Complex.I w (by simp)) (hd Complex.I w (by simp))))

lemma massDensity_far {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) {w : ℂ} (hw : ξL ≤ w.re) :
    massDensity Ψ Ψ w = 0 := by
  simp [massDensity, dξ, dθ, h.fderiv_far hw]

lemma massDensity_conj {Ψ : ℂ → ℂ} (he : ∀ w, Ψ (conj w) = Ψ w) (w : ℂ) :
    massDensity Ψ Ψ (conj w) = massDensity Ψ Ψ w := by
  simp only [massDensity, dξ_conj he, dθ_conj he, map_neg]
  ring

lemma integrableOn_massDensity {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξ₀ : ℝ} (h : StreamHyp Ψ c₀ ξ₀) (a b c e : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => massDensity Ψ Ψ (p.1 + p.2 * Complex.I)) (Ioo a b ×ˢ Ioo c e) := by
  obtain ⟨C, hC⟩ := massDensity_bound h
  exact IntegrableOn.of_bound (volume_prod_Ioo_lt_top a b c e)
    ((measurable_massDensity Ψ).comp measurable_rectMap).aestronglyMeasurable C (ae_of_all _ fun p => hC _)

/-- The mass integral over the half strip is twice the integral over `(0, ξL) × (0, π)`, for an even stream. -/
theorem halfStrip_mass_eq {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
    (he : ∀ w, Ψ (conj w) = Ψ w) :
    ∫ w in halfStrip, massDensity Ψ Ψ w =
      2 * ∫ p in Ioo 0 ξL ×ˢ Ioo 0 π, massDensity Ψ Ψ (p.1 + p.2 * Complex.I) := by
  set S' : Set ℂ := Complex.re ⁻¹' Ioo 0 ξL ∩ Complex.im ⁻¹' Ioo (-π) π
  have hsub : S' ⊆ halfStrip := fun w hw => ⟨hw.1.1, hw.2⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_halfStrip hsub
    (fun w hw => massDensity_far h (not_lt.1 fun hlt => hw.2 ⟨⟨hw.1.1, hlt⟩, hw.1.2⟩))]
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (massDensity Ψ Ψ) S']
  have hmap : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + p.2 * Complex.I :=
    fun p => by apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' S' = Ioo 0 ξL ×ˢ Ioo (-π) π := by
    ext p
    simp [S', Complex.measurableEquivRealProd_symm_apply]
  simp only [hpre, hmap]
  have hint := integrableOn_massDensity h 0 ξL (-π) π
  have hint2 := integrableOn_massDensity h 0 ξL 0 π
  rw [Measure.volume_eq_prod] at hint hint2 ⊢
  rw [setIntegral_prod _ hint, setIntegral_prod _ hint2, ← integral_const_mul]
  obtain ⟨C, hC⟩ := massDensity_bound h
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ _ => ?_
  refine integral_Ioo_even (fun θ => ?_) ?_
  · have hc : ((ξ : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) = conj ((ξ : ℂ) + (θ : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [hc, massDensity_conj he]
  · have hm : Measurable fun θ : ℝ => massDensity Ψ Ψ (ξ + θ * Complex.I) :=
      (measurable_massDensity Ψ).comp
        (measurable_const.add (Complex.continuous_ofReal.measurable.mul measurable_const))
    exact IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable C (ae_of_all _ fun θ => hC _)

/-- **The squared L² norm of a trial field is the mass integral.** -/
theorem norm_ι_trial_sq (x : ℕ → ℂ) :
    ‖VK.ι (rotKappa 1) (VK.toVκ (rotKappa 1)
      (streamField (trialPsi x) (x 0) ξL (trial_streamHyp x) (rotKappa 1)))‖ ^ 2 = progMass2 x := by
  have h1 := norm_ι_streamField_sq (trial_streamHyp x) (rotKappa 1)
  rw [halfStrip_mass_eq (trial_streamHyp x) (trialPsi_even x)] at h1
  have h2 : ∫ p in Ioo 0 ξL ×ˢ Ioo 0 π, massDensity (trialPsi x) (trialPsi x) (p.1 + p.2 * Complex.I) =
      ((progMass2 x : ℝ) : ℂ) := by
    rw [progMass2, ← integral_complex_ofReal]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ => ?_
    rw [massDensity_self, progMassDensity]
  rw [h2] at h1
  have h3 : ((‖VK.ι (rotKappa 1) (VK.toVκ (rotKappa 1)
      (streamField (trialPsi x) (x 0) ξL (trial_streamHyp x) (rotKappa 1)))‖ ^ 2 : ℝ) : ℂ) =
      ((progMass2 x : ℝ) : ℂ) := by rw [h1]; ring
  exact_mod_cast h3

/-- On every open cell the mass density is the kernel's cell density. -/
theorem progMassDensity_eq_cell (x : ℕ → ℂ) {i j : ℕ} (hi : i < 536) (hj : j < 49) {p : ℝ × ℝ}
    (hp : p ∈ cellRect i j) : progMassDensity (trialPsi x) p = cellMassDensity x i j p := by
  set w : ℂ := p.1 + p.2 * Complex.I
  have hw : (w.re, w.im) ∈ cellRect i j := by simpa [w] using hp
  obtain ⟨e1, e2, -⟩ := derivs_of_eq_Qf (pk_hasDerivAt bx i 0) (pk_hasDerivAt bx i 1)
    (pk_hasDerivAt θk j 0) (pk_hasDerivAt θk j 1) (cellCoef x i j) (trialPsi_eventually_cell x hi hj hw)
  have hre : w.re = p.1 := by simp [w]
  have him : w.im = p.2 := by simp [w]
  simp only [progMassDensity, cellMassDensity]
  rw [show ((p.1 : ℂ) + p.2 * Complex.I) = w from rfl, e1, e2]
  simp only [Qf, cellPoly, hre, him]

lemma integrableOn_progMassDensity (x : ℕ → ℂ) (s : Set (ℝ × ℝ)) (hs : volume s < ⊤) :
    IntegrableOn (progMassDensity (trialPsi x)) s := by
  obtain ⟨C, hC⟩ := massDensity_bound (trial_streamHyp x)
  have hm : Measurable (progMassDensity (trialPsi x)) := by
    have hξ : Measurable (dξ (trialPsi x)) := measurable_fderiv_apply_const ℝ _ 1
    have hθ : Measurable (dθ (trialPsi x)) := measurable_fderiv_apply_const ℝ _ Complex.I
    exact ((hξ.comp measurable_rectMap).norm.pow_const 2).add ((hθ.comp measurable_rectMap).norm.pow_const 2)
  refine IntegrableOn.of_bound hs hm.aestronglyMeasurable C (ae_of_all _ fun p => ?_)
  have e := hC (p.1 + p.2 * Complex.I)
  rw [massDensity_self, Complex.norm_real] at e
  simpa [progMassDensity] using e

theorem progMass2_eq_cellMassSum (x : ℕ → ℂ) : progMass2 x = cellMassSum x := by
  rw [progMass2, integral_rect_eq_cells fun i _ j _ =>
    integrableOn_progMassDensity x _ (volume_prod_Ioo_lt_top _ _ _ _)]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp =>
    progMassDensity_eq_cell x (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hp

/-! ## The clause `hMass` of `cylinder_wake` -/

/-- The stream vector of the compressed reference trial `C₀ 0 0` (side 0, order '00'). -/
def massVec (C : Compressed.CompressedArchive) : ℕ → ℂ := Compressed.xc (C.coeff 0 0)

theorem C0_zero_zero (C : Compressed.CompressedArchive) :
    Compressed.C0 C 0 0 = VK.toVκ (rotKappa 1)
      (streamField (trialPsi (massVec C)) (massVec C 0) ξL (trial_streamHyp _) (rotKappa 1)) := by
  rw [Compressed.C0, if_neg (show (0:ℕ) ≠ 3 by norm_num), Compressed.compressedV, dif_pos (show (0:ℕ) < 2 ∧ (0:ℕ) < 3 by norm_num)]
  rfl

theorem modeNorm_C0_sq (A : TrialArchive) (C : Compressed.CompressedArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) :
    modeNorm (trialPencil A W LC) (Compressed.C0 C 0 0) ^ 2 = progMass2 (massVec C) := by
  rw [show modeNorm (trialPencil A W LC) (Compressed.C0 C 0 0) =
      ‖VK.ι (rotKappa 1) (Compressed.C0 C 0 0)‖ from pencilAt_modeNorm _ _ _ _, C0_zero_zero,
    norm_ι_trial_sq]

/-- **`hMass` from the certified enclosure of the mass integral.** -/
theorem hMass_of_progMass2 (A : TrialArchive) (C : Compressed.CompressedArchive)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁)
    (hb : 1.803 ^ 2 < progMass2 (massVec C) ∧ progMass2 (massVec C) < 1.804 ^ 2) :
    1.803 ^ 2 < modeNorm (trialPencil A W LC) (Compressed.C0 C 0 0) ^ 2 ∧
      modeNorm (trialPencil A W LC) (Compressed.C0 C 0 0) ^ 2 < 1.804 ^ 2 := by
  rw [modeNorm_C0_sq]; exact hb

/-- **`hMass` from the certified cell sums** (the kernel's quantity, cell by cell). -/
theorem hMass_of_cellMassSum (A : TrialArchive) (C : Compressed.CompressedArchive)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁)
    (hb : 1.803 ^ 2 < cellMassSum (massVec C) ∧ cellMassSum (massVec C) < 1.804 ^ 2) :
    1.803 ^ 2 < modeNorm (trialPencil A W LC) (Compressed.C0 C 0 0) ^ 2 ∧
      modeNorm (trialPencil A W LC) (Compressed.C0 C 0 0) ^ 2 < 1.804 ^ 2 := by
  rw [modeNorm_C0_sq, progMass2_eq_cellMassSum]; exact hb

/-- Control (must fail): the mass identity with the `½` of the full strip kept on the half rectangle is
false for every nonzero trial field (`‖ι v‖² = ½ progMass2` would force `progMass2 = 0`). -/
theorem not_half_progMass2 (x : ℕ → ℂ) (hx : progMass2 x ≠ 0) :
    ‖VK.ι (rotKappa 1) (VK.toVκ (rotKappa 1)
      (streamField (trialPsi x) (x 0) ξL (trial_streamHyp x) (rotKappa 1)))‖ ^ 2 ≠ progMass2 x / 2 := by
  rw [norm_ι_trial_sq]; intro h; apply hx; linarith

end Compression
end Karman.Wake

#print axioms Karman.Wake.Compression.norm_ι_trial_sq
#print axioms Karman.Wake.Compression.progMass2_eq_cellMassSum
#print axioms Karman.Wake.Compression.hMass_of_progMass2
#print axioms Karman.Wake.Compression.hMass_of_cellMassSum
