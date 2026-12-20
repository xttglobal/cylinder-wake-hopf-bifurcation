import Karman.ParitySplit
import Karman.CompressedFields
import Karman.BaseVariation
import Karman.SectorPencil
import Karman.WakeFlow

/-! # The concrete parity facts for `cylinder_wake_sector`

Step 2 of `notes/lean/sector-transfer-spec.md`. With R = `reflV (rotKappa 1)` (u ↦ (u₀, −u₁)(x₁, −x₂) on
E₁ = V_κ(rotKappa 1), ParitySplit.lean):

1. R reverses every trial field `trialV A k j` and every compressed field `Compressed.C0 C l j`: their
   streams `trialPsi x (log z)` are even under z ↦ z̄ (`rho_neg`), and the rotated gradient of an even stream
   is reversed by the reflection (`reflY_curlOf_even`).
2. `OddData R (pencilAt V z W)` whenever R reverses V and commutes with W (`oddData_pencilAt`).
3. R commutes with `realW g l` for g symmetric (the base field: `symmY_transportField`), and with
   `frozenWae g l z` for every complex z: the complex base flow C(z) is symmetric at every point off the axis
   (`baseFlowC_symm`), from the oddness of the complex stream (`baseStreamC_rYL`).
4. The steady correction `correction l (wakeFlow … l).vel` is symmetric at every point for l ∈ I
   (`symmY_correction_wake`), so the concrete real and frozen pencils satisfy `OddData` for l ∈ I and
   every z (`oddData_trialPencil_wake`, `oddData_trialFrozen_wake`), in particular the hypotheses `hodd`,
   `hoddF`, `hV`, `hC` of `cylinder_wake_sector` (`sector_parity_facts`).
-/

noncomputable section
namespace Karman.Wake
namespace SectorFacts
open MeasureTheory Filter Set
open scoped ComplexConjugate Topology
open VK TrialData

/-! ## 1. The trial fields are odd -/

lemma toC_rYL (p : Point) : toC (rYL p) = conj (toC p) := by
  show Complex.equivRealProdCLM.symm (rYL p) = conj (Complex.equivRealProdCLM.symm p)
  rw [Complex.equivRealProdCLM_symm_apply, Complex.equivRealProdCLM_symm_apply, rYL_apply]
  apply Complex.ext <;> simp

lemma trialPsi_conj (x : ℕ → ℂ) (w : ℂ) : trialPsi x (conj w) = trialPsi x w := by
  simp only [trialPsi, Complex.conj_re, Complex.conj_im, TrialAngular.rho_neg]

/-- The planar trial stream is even under (x₁, x₂) ↦ (x₁, −x₂). -/
lemma liftStream_trialPsi_rYL (x : ℕ → ℂ) (c₀ : ℂ) (p : Point) :
    liftStream (trialPsi x) c₀ (rYL p) = liftStream (trialPsi x) c₀ p := by
  unfold liftStream
  rw [toC_rYL]
  by_cases h : toC p = 0
  · rw [if_pos (by rw [h, map_zero]), if_pos h]
  · rw [if_neg (fun h' => h (by simpa using h')), if_neg h, Complex.log_conj_eq_ite]
    split_ifs
    · rfl
    · exact trialPsi_conj x _

/-- The rotated gradient of an even stream is reversed by the reflection. -/
lemma reflY_curlOf_even (c : ℂ) {ψ : Point → ℂ} (hψ : ∀ p, ψ (rYL p) = ψ p) :
    reflY (curlOf c ψ) = -curlOf c ψ := by
  have hD : ∀ p, fderiv ℝ ψ p = (fderiv ℝ ψ (rYL p)).comp (rYL : Point →L[ℝ] Point) := by
    intro p
    have e : ψ = ψ ∘ rYL := funext fun q => (hψ q).symm
    conv_lhs => rw [e]
    exact rYL.comp_right_fderiv
  funext p k
  have h1 : fderiv ℝ ψ p (axis 1) = -fderiv ℝ ψ (rYL p) (axis 1) := by
    rw [hD p, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, rYL_axis1, map_neg]
  have h0 : fderiv ℝ ψ p (axis 0) = fderiv ℝ ψ (rYL p) (axis 0) := by
    rw [hD p, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, rYL_axis0]
  revert k
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [reflY_apply, Pi.neg_apply, Pi.neg_apply, ySgn_zero, one_mul]
    simp only [curlOf, ↓reduceIte, h1]
    ring
  · rw [reflY_apply, Pi.neg_apply, Pi.neg_apply, ySgn_one]
    simp only [curlOf, if_neg (show (1 : Idx) ≠ 0 by decide), h0]
    ring

/-- The trial field of a stored stream vector is odd. -/
theorem reflV_streamField_trial (x : ℕ → ℂ) (c₀ : ℂ) (ξ : ℝ) (h : StreamHyp (trialPsi x) c₀ ξ) :
    reflV (rotKappa 1) (toVκ (rotKappa 1) (streamField (trialPsi x) c₀ ξ h (rotKappa 1))) =
      -toVκ (rotKappa 1) (streamField (trialPsi x) c₀ ξ h (rotKappa 1)) := by
  rw [reflV_toVκ]
  have e : reflT (rotKappa 1) (streamField (trialPsi x) c₀ ξ h (rotKappa 1)) =
      -streamField (trialPsi x) c₀ ξ h (rotKappa 1) := TestSol.ext (by
    rw [reflT_val, streamField_val, reflY_curlOf_even _ (liftStream_trialPsi_rYL x c₀)]
    rfl)
  rw [e]
  exact UniformSpace.Completion.coe_neg _

/-- **R reverses the trial fields.** -/
theorem reflV_trialV (A : TrialArchive) (k j : ℕ) :
    reflV (rotKappa 1) (trialV A k j) = -trialV A k j := by
  unfold trialV
  split_ifs
  · exact reflV_streamField_trial _ _ _ _
  · rw [map_zero, neg_zero]

/-- **R reverses the compressed fields.** -/
theorem reflV_C0 (C : Compressed.CompressedArchive) (l j : ℕ) :
    reflV (rotKappa 1) (Compressed.C0 C l j) = -Compressed.C0 C l j := by
  unfold Compressed.C0 Compressed.compressedV
  split_ifs <;> first
    | exact reflV_streamField_trial _ _ _ _
    | rw [map_zero, neg_zero]

/-! ## 2. The pencil at z -/

theorem reflV_trialU (V : ℕ → ℕ → E₁) (hV : ∀ k j, reflV (rotKappa 1) (V k j) = -V k j) (s t : ℂ) :
    reflV (rotKappa 1) (trialU V s t) = -trialU V s t := by
  simp only [trialU, map_sum, map_smul, hV, smul_neg, Finset.sum_neg_distrib]

theorem reflV_trialZ (V : ℕ → ℕ → E₁) (hV : ∀ k j, reflV (rotKappa 1) (V k j) = -V k j) (s t : ℂ) :
    reflV (rotKappa 1) (trialZ V s t) = -trialZ V s t := by
  simp only [trialZ, map_sum, map_smul, hV, smul_neg, Finset.sum_neg_distrib]

theorem reflV_unitOf {x : E₁} (hx : reflV (rotKappa 1) x = -x) :
    reflV (rotKappa 1) (unitOf x) = -unitOf x := by
  rw [unitOf, map_smul, hx, smul_neg]

/-- **`OddData` of the pencil at z** from odd trial fields and a commuting transport block. -/
theorem oddData_pencilAt (V : ℕ → ℕ → E₁) (hV : ∀ k j, reflV (rotKappa 1) (V k j) = -V k j)
    (z : ℂ) (W : E₁ →L[ℂ] E₁) (hW : Commutes (rotKappa 1) W) :
    StreamPencil.OddData (reflV (rotKappa 1)) (pencilAt V z W) where
  invol := reflV_reflV _
  L := (((commutes_gradOp _).smul _).add ((commutes_massOp _).smul _)).add (hW.smul _)
  M := (commutes_massOp _).smul _
  u := reflV_unitOf (reflV_trialU V hV _ 0)
  z := reflV_unitOf (reflV_trialZ V hV _ 0)
  U t := reflV_trialU V hV _ t
  Z t := reflV_trialZ V hV _ t

/-! ## 3. Commuting transport blocks -/

theorem commutes_transOpOf {g : Point → Idx → ℝ} (hg : SymmY g) :
    Commutes (rotKappa 1) (transOpOf g) := by
  unfold transOpOf
  split_ifs with h
  · exact commutes_transOp _ _ _ _ _ hg
  · intro x
    simp

theorem symmY_indicator {b : Point → Idx → ℝ} (hb : SymmY b) (c : ℝ) :
    SymmY ({x | ∀ k, |b x k| ≤ c}.indicator b) := by
  filter_upwards [hb] with x hx
  obtain ⟨h0, h1⟩ := hx
  have habs : ∀ k, |b (x.1, -x.2) k| = |b x k| :=
    Fin.forall_fin_two.2 ⟨by rw [h0], by rw [h1, abs_neg]⟩
  have hmem : (x.1, -x.2) ∈ {x : Point | ∀ k, |b x k| ≤ c} ↔ x ∈ {x : Point | ∀ k, |b x k| ≤ c} := by
    simp only [Set.mem_setOf_eq, habs]
  by_cases hx : x ∈ {x : Point | ∀ k, |b x k| ≤ c}
  · rw [Set.indicator_of_mem (hmem.2 hx), Set.indicator_of_mem hx]
    exact ⟨h0, h1⟩
  · rw [Set.indicator_of_notMem (mt hmem.1 hx), Set.indicator_of_notMem hx]
    simp

theorem commutes_transOpAE {b : Point → Idx → ℝ} (hb : SymmY b) :
    Commutes (rotKappa 1) (transOpAE b) := by
  unfold transOpAE
  split_ifs with h
  · exact commutes_transOpOf (symmY_indicator hb _)
  · intro x
    simp

theorem commutes_transOpCAE {b : Point → Idx → ℂ}
    (hb : ∀ᵐ x ∂dx, b (x.1, -x.2) 0 = b x 0 ∧ b (x.1, -x.2) 1 = -b x 1) :
    Commutes (rotKappa 1) (transOpCAE b) := by
  unfold transOpCAE
  refine (commutes_transOpAE ?_).add ((commutes_transOpAE ?_).smul _)
  · filter_upwards [hb] with x hx
    exact ⟨by simp only [hx.1], by simp only [hx.2, Complex.neg_re]⟩
  · filter_upwards [hb] with x hx
    exact ⟨by simp only [hx.1], by simp only [hx.2, Complex.neg_im]⟩

theorem commutes_realW {g : Point → Idx → ℝ} (hg : SymmY g) (l : ℝ) :
    Commutes (rotKappa 1) (realW g l) := by
  unfold realW baseTransport
  exact (commutes_transOp _ _ _ _ _ (symmY_transportField l)).add (commutes_transOpOf hg)

/-! ### The complex base flow is symmetric -/

/-- The complex total stream is odd in x₂ off the axis. -/
theorem baseStreamC_rYL (z : ℂ) {x : Point} (hx : x.2 ≠ 0) :
    baseStreamC z (rYL x) = -baseStreamC z x := by
  simp only [baseStreamC, rYL_apply, neg_sq]
  split_ifs with h1 h2 h3 h3
  · simp
  all_goals first
    | (exfalso; linarith)
    | exact absurd (le_antisymm (by linarith) (by linarith)) hx
    | (push_cast; ring)

/-- C(z) is symmetric at every point off the axis, for every complex z. -/
theorem baseFlowC_symm (z : ℂ) {x : Point} (hx : x.2 ≠ 0) :
    Base.baseFlowC z (x.1, -x.2) 0 = Base.baseFlowC z x 0 ∧
      Base.baseFlowC z (x.1, -x.2) 1 = -Base.baseFlowC z x 1 := by
  set f := baseStreamC z with hf
  have hev : (f ∘ rYL) =ᶠ[𝓝 x] (fun y => -f y) := by
    have ho : IsOpen {y : Point | y.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    filter_upwards [ho.mem_nhds hx] with y hy
    exact baseStreamC_rYL z hy
  have hD : (fderiv ℝ f (rYL x)).comp (rYL : Point →L[ℝ] Point) = -fderiv ℝ f x := by
    rw [← rYL.comp_right_fderiv, hev.fderiv_eq]
    exact fderiv_neg
  have hv : ∀ v, fderiv ℝ f (rYL x) (rYL v) = -fderiv ℝ f x v := fun v => by
    have := congrArg (fun L : Point →L[ℝ] ℂ => L v) hD
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearEquiv.coe_coe] at this
    exact this
  have a0 : fderiv ℝ f (x.1, -x.2) ((0 : ℝ), (1 : ℝ)) = fderiv ℝ f x ((0 : ℝ), (1 : ℝ)) := by
    have e : ((0 : ℝ), (1 : ℝ)) = rYL (-((0 : ℝ), (1 : ℝ))) := by ext <;> simp
    have := hv (-((0 : ℝ), (1 : ℝ)))
    rw [← e, map_neg, neg_neg] at this
    exact this
  have a1 : fderiv ℝ f (x.1, -x.2) ((1 : ℝ), (0 : ℝ)) = -fderiv ℝ f x ((1 : ℝ), (0 : ℝ)) := by
    have e : ((1 : ℝ), (0 : ℝ)) = rYL ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    have := hv ((1 : ℝ), (0 : ℝ))
    rw [← e] at this
    exact this
  refine ⟨?_, ?_⟩
  · simp only [Base.baseFlowC, ↓reduceIte]
    rw [a0]
  · simp only [Base.baseFlowC, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    rw [a1, neg_neg]

theorem ae_off_axis : ∀ᵐ x ∂dx, x.2 ≠ 0 :=
  ae_restrict_of_ae <| (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae
    ((volume : Measure ℝ).ae_ne 0)

/-- **The frozen block commutes with R for every complex z** (g symmetric). -/
theorem commutes_frozenWae {g : Point → Idx → ℝ} (hg : SymmY g) (l : ℝ) (z : ℂ) :
    Commutes (rotKappa 1) (frozenWae g l z) := by
  unfold frozenWae
  refine (commutes_realW hg l).add (commutes_transOpCAE ?_)
  filter_upwards [ae_off_axis] with x hx
  obtain ⟨a0, a1⟩ := baseFlowC_symm z hx
  obtain ⟨b0, b1⟩ := baseFlowC_symm (l : ℂ) hx
  refine ⟨?_, ?_⟩
  · rw [a0, b0]
  · rw [a1, b1]
    ring

/-! ## 4. The steady correction and the concrete pencils -/

variable {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]

/-- For l ∈ I the steady correction is symmetric at every point. -/
theorem symmY_correction_wake (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow) {l : ℝ} (hl : l ∈ I) :
    SymmY (correction l (wakeFlow o F raw outside l).vel) := by
  rw [wakeFlow, if_pos hl, correction_mirrorFlow]
  refine ae_of_all _ fun y => ?_
  simp [mirrorCorrection, add_comm, ← neg_div, neg_sub]

/-- **The real pencil satisfies `OddData` for l ∈ I.** -/
theorem oddData_trialPencil_wake (TA : TrialArchive) (W : ℝ → E₁ →L[ℂ] E₁)
    (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (hW : W = fun l => realW (correction l (wakeFlow o F raw outside l).vel) l) :
    ∀ l ∈ I, StreamPencil.OddData (reflV (rotKappa 1)) (trialPencil TA W l) := by
  intro l hl
  subst hW
  exact oddData_pencilAt _ (reflV_trialV TA) _ _
    (commutes_realW (symmY_correction_wake o F raw outside hl) l)

/-- **The frozen pencil satisfies `OddData` for l ∈ I and every z.** -/
theorem oddData_trialFrozen_wake (TA : TrialArchive) (Wf : ℝ → ℂ → E₁ →L[ℂ] E₁)
    (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (hWf : Wf = fun l z => frozenWae (correction l (wakeFlow o F raw outside l).vel) l z) :
    ∀ l ∈ I, ∀ z : ℂ, StreamPencil.OddData (reflV (rotKappa 1)) (trialFrozen TA Wf l z) := by
  intro l hl z
  subst hWf
  exact oddData_pencilAt _ (reflV_trialV TA) _ _
    (commutes_frozenWae (symmY_correction_wake o F raw outside hl) l z)

theorem J_subset_I : J ⊆ I := fun l hl => by
  simp only [I, J, Set.mem_Icc] at hl ⊢
  constructor <;> linarith [hl.1, hl.2]

/-- **The added hypotheses of `cylinder_wake_sector`** for the concrete chain of `_rem15`
(R = `reflV (rotKappa 1)`, realP = `trialPencil TA W`, frozenP = `trialFrozen TA Wf`, V = `trialV TA`,
C₀ = `Compressed.C0 CA`), in the shapes of its binders `hR`, `hodd`, `hoddF`, `hV`, `hC`. -/
theorem sector_parity_facts (TA : TrialArchive) (CA : Compressed.CompressedArchive)
    (W : ℝ → E₁ →L[ℂ] E₁) (Wf : ℝ → ℂ → E₁ →L[ℂ] E₁)
    (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (hW : W = fun l => realW (correction l (wakeFlow o F raw outside l).vel) l)
    (hWf : Wf = fun l z => frozenWae (correction l (wakeFlow o F raw outside l).vel) l z) :
    (∀ x, reflV (rotKappa 1) (reflV (rotKappa 1) x) = x) ∧
    (∀ l ∈ I, StreamPencil.OddData (reflV (rotKappa 1)) (trialPencil TA W l)) ∧
    (∀ l ∈ J, ∀ z ∈ Metric.closedBall (l : ℂ) 0.014,
      StreamPencil.OddData (reflV (rotKappa 1)) (trialFrozen TA Wf l z)) ∧
    (∀ l j, reflV (rotKappa 1) (trialV TA l j) = -trialV TA l j) ∧
    (∀ l j, reflV (rotKappa 1) (Compressed.C0 CA l j) = -Compressed.C0 CA l j) :=
  ⟨reflV_reflV _, oddData_trialPencil_wake TA W o F raw outside hW,
    fun l hl z _ => oddData_trialFrozen_wake TA Wf o F raw outside hWf l (J_subset_I hl) z,
    reflV_trialV TA, reflV_C0 CA⟩

end SectorFacts
end Karman.Wake

#print axioms Karman.Wake.SectorFacts.reflV_trialV
#print axioms Karman.Wake.SectorFacts.reflV_C0
#print axioms Karman.Wake.SectorFacts.baseFlowC_symm
#print axioms Karman.Wake.SectorFacts.oddData_trialPencil_wake
#print axioms Karman.Wake.SectorFacts.oddData_trialFrozen_wake
#print axioms Karman.Wake.SectorFacts.sector_parity_facts
