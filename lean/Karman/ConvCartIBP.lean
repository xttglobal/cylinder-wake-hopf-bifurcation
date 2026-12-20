import Karman.ConvCart

/-! # The integration by parts behind the order-0 convection identity

`ibp_transport`: for a trial field `u` (`VK.LipSol`) and Lipschitz `G i j`, `h` on the plane,

  `∫ Σ_j conj(u_j) (Σ_i ∂ᵢ G_ij − ∂_j h) = −∫ Σ_{i,j} conj(∂ᵢ u_j) G_ij`.

With `G_ij = bᵢ V_j + Vᵢ b_j` and `h = b·V` the right side is the transport form and the left side is the
pairing with `(b·∇)V + (V·∇)b − ∇(b·V)` (once `div b = div V = 0`), the representer of the direct side.
-/

noncomputable section
namespace Karman.Wake
namespace Stress
open MeasureTheory Set Filter
open scoped ComplexConjugate Real NNReal

theorem ibp_transport {u : Field ℂ} (hu : VK.LipSol u) {G : Idx → Idx → Point → ℂ}
    {K : Idx → Idx → ℝ≥0} (hG : ∀ i j, LipschitzWith (K i j) (G i j)) {h : Point → ℂ} {Kh : ℝ≥0}
    (hh : LipschitzWith Kh h) :
    ∫ x, ∑ j : Idx, conj (u x j) * ((∑ i : Idx, partialD i (G i j) x) - partialD j h x) =
      -∫ x, ∑ i : Idx, ∑ j : Idx, conj (partialD i u x j) * G i j x := by
  obtain ⟨K0, hK0⟩ := hu.comp_lip 0
  obtain ⟨K1, hK1⟩ := hu.comp_lip 1
  have c0 := hu.comp_cpt 0
  have c1 := hu.comp_cpt 1
  have I00 := HQ.integrable_ibp hK0 c0 (hG 0 0) 0
  have I10 := HQ.integrable_ibp hK0 c0 (hG 1 0) 1
  have I01 := HQ.integrable_ibp hK1 c1 (hG 0 1) 0
  have I11 := HQ.integrable_ibp hK1 c1 (hG 1 1) 1
  have J0 := HQ.integrable_ibp hK0 c0 hh 0
  have J1 := HQ.integrable_ibp hK1 c1 hh 1
  have D00 := HQ.integrable_dfg hK0 c0 (hG 0 0) 0
  have D10 := HQ.integrable_dfg hK0 c0 (hG 1 0) 1
  have D01 := HQ.integrable_dfg hK1 c1 (hG 0 1) 0
  have D11 := HQ.integrable_dfg hK1 c1 (hG 1 1) 1
  have Z00 := HQ.ibp_zero hK0 c0 (hG 0 0) 0
  have Z10 := HQ.ibp_zero hK0 c0 (hG 1 0) 1
  have Z01 := HQ.ibp_zero hK1 c1 (hG 0 1) 0
  have Z11 := HQ.ibp_zero hK1 c1 (hG 1 1) 1
  have Y0 := HQ.ibp_zero hK0 c0 hh 0
  have Y1 := HQ.ibp_zero hK1 c1 hh 1
  have hD := ((D00.add D10).add D01).add D11
  have hI := ((((I00.add I10).add I01).add I11).sub J0).sub J1
  have e : (fun x => ∑ j : Idx, conj (u x j) * ((∑ i : Idx, partialD i (G i j) x) - partialD j h x))
      =ᵐ[volume] fun x =>
      (((((conj (partialD 0 (fun y => u y 0) x) * G 0 0 x + conj (u x 0) * partialD 0 (G 0 0) x) +
        (conj (partialD 1 (fun y => u y 0) x) * G 1 0 x + conj (u x 0) * partialD 1 (G 1 0) x)) +
        (conj (partialD 0 (fun y => u y 1) x) * G 0 1 x + conj (u x 1) * partialD 0 (G 0 1) x)) +
        (conj (partialD 1 (fun y => u y 1) x) * G 1 1 x + conj (u x 1) * partialD 1 (G 1 1) x)) -
        (conj (partialD 0 (fun y => u y 0) x) * h x + conj (u x 0) * partialD 0 h x) -
        (conj (partialD 1 (fun y => u y 1) x) * h x + conj (u x 1) * partialD 1 h x)) -
      (((conj (partialD 0 (fun y => u y 0) x) * G 0 0 x +
        conj (partialD 1 (fun y => u y 0) x) * G 1 0 x) +
        conj (partialD 0 (fun y => u y 1) x) * G 0 1 x) +
        conj (partialD 1 (fun y => u y 1) x) * G 1 1 x) := by
    filter_upwards [hu.ae_diff, ae_div_zero hu] with x hd hdiv
    rw [VK.partialD_comp hd 0 0, VK.partialD_comp hd 1 1, VK.partialD_comp hd 0 1,
      VK.partialD_comp hd 1 0]
    have hc : conj (partialD 0 u x 0) + conj (partialD 1 u x 1) = 0 := by
      rw [← map_add, hdiv, map_zero]
    simp only [Fin.sum_univ_two]
    linear_combination (h x) * hc
  have f : (fun x => ∑ i : Idx, ∑ j : Idx, conj (partialD i u x j) * G i j x) =ᵐ[volume] fun x =>
      ((conj (partialD 0 (fun y => u y 0) x) * G 0 0 x +
        conj (partialD 1 (fun y => u y 0) x) * G 1 0 x) +
        conj (partialD 0 (fun y => u y 1) x) * G 0 1 x) +
        conj (partialD 1 (fun y => u y 1) x) * G 1 1 x := by
    filter_upwards [hu.ae_diff] with x hd
    rw [VK.partialD_comp hd 0 0, VK.partialD_comp hd 1 1, VK.partialD_comp hd 0 1,
      VK.partialD_comp hd 1 0]
    simp only [Fin.sum_univ_two]
    ring
  have s0 := integral_sub hI hD
  simp only [Pi.add_apply, Pi.sub_apply] at s0
  rw [integral_congr_ae e, integral_congr_ae f, s0]
  have s1 := integral_sub (((I00.add I10).add I01).add I11 |>.sub J0) J1
  have s2 := integral_sub (((I00.add I10).add I01).add I11) J0
  have s3 := integral_add ((I00.add I10).add I01) I11
  have s4 := integral_add (I00.add I10) I01
  have s5 := integral_add I00 I10
  simp only [Pi.add_apply, Pi.sub_apply] at s1 s2 s3 s4 s5
  rw [s1, s2, s3, s4, s5, Z00, Z10, Z01, Z11, Y0, Y1]
  simp

/-- **Order 0, direct side, from a pointwise identity and two Lipschitz statements.** Let `b` be a
representative of `transportField l` a.e. on Ω such that the products `G_ij = bᵢ V_j + Vᵢ b_j` and
`h = b·V` (`V` the trial) are Lipschitz on the plane, and suppose that a.e. on Ω the pairing integrand of the
direct convection triple at `λ = l` equals `λ_c Σ_j conj(w_j)(Σ_i ∂ᵢ G_ij − ∂_j h)`. Then the direct case of
`ConvZeroNear` holds at `l` for this `w`. -/
theorem convZero_direct {l : ℝ} {A : TrialData.TrialArchive} {k : Fin 2} (hk : k ≠ 1) {n : Fin 6}
    {w : VK.TestSol κ₁} {b : Point → Idx → ℝ} (hb : ∀ᵐ x ∂dx, ∀ i, b x i = transportField l x i)
    {K : Idx → Idx → ℝ≥0}
    (hG : ∀ i j, LipschitzWith (K i j) (fun x => (b x i : ℂ) * (trialSol A k n).val x j +
      (trialSol A k n).val x i * (b x j : ℂ)))
    {Kh : ℝ≥0} (hh : LipschitzWith Kh (fun x => ∑ i : Idx, (b x i : ℂ) * (trialSol A k n).val x i))
    (hpt : ∀ᵐ x ∂dx, flatPair (convP (fieldAt l) false 0 (trialLap A k n) (trialDx A k n)
        (trialDt A k n)) w.val x = (LC : ℂ) * ∑ j : Idx, conj (w.val x j) *
        ((∑ i : Idx, partialD i (fun y => (b y i : ℂ) * (trialSol A k n).val y j +
          (trialSol A k n).val y i * (b y j : ℂ)) x) -
        partialD j (fun y => ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x)) :
    convLHS A (fieldAt l) k n 0 w = (LC : ℂ) * transForm (transportField l) (trialSol A k n) w := by
  have hkf : decide (k = 1) = false := by simp [hk]
  have hI := ibp_transport (G := fun i j y => (b y i : ℂ) * (trialSol A k n).val y j +
      (trialSol A k n).val y i * (b y j : ℂ)) w.lip hG hh
  have e1 : ∫ x, ∑ i : Idx, ∑ j : Idx, conj (partialD i w.val x j) *
        (((transportField l x i : ℝ) : ℂ) * (trialSol A k n).val x j +
          (trialSol A k n).val x i * ((transportField l x j : ℝ) : ℂ)) ∂dx =
      ∫ x, ∑ i : Idx, ∑ j : Idx, conj (partialD i w.val x j) *
        ((b x i : ℂ) * (trialSol A k n).val x j + (trialSol A k n).val x i * (b x j : ℂ)) ∂dx :=
    integral_congr_ae (hb.mono fun x hx => by simp only [hx])
  have e2 : ∫ x, ∑ i : Idx, ∑ j : Idx, conj (partialD i w.val x j) *
        ((b x i : ℂ) * (trialSol A k n).val x j + (trialSol A k n).val x i * (b x j : ℂ)) ∂dx =
      ∫ x, ∑ i : Idx, ∑ j : Idx, conj (partialD i w.val x j) *
        ((b x i : ℂ) * (trialSol A k n).val x j + (trialSol A k n).val x i * (b x j : ℂ)) := by
    rw [dx]
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [ae_ne_circle] with x hx hxΩ
    have hlt : radius x < 1 := by
      simp only [Ω, mem_setOf_eq, not_lt] at hxΩ
      exact lt_of_le_of_ne hxΩ hx
    simp [VK.partialD_eq_zero_of_lt w.lip hlt]
  have e3 : ∫ x, ∑ j : Idx, conj (w.val x j) *
        ((∑ i : Idx, partialD i (fun y => (b y i : ℂ) * (trialSol A k n).val y j +
          (trialSol A k n).val y i * (b y j : ℂ)) x) -
        partialD j (fun y => ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x) ∂dx =
      ∫ x, ∑ j : Idx, conj (w.val x j) *
        ((∑ i : Idx, partialD i (fun y => (b y i : ℂ) * (trialSol A k n).val y j +
          (trialSol A k n).val y i * (b y j : ℂ)) x) -
        partialD j (fun y => ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x) := by
    rw [dx]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    simp [w.lip.2.2.1 x hx]
  unfold convLHS
  rw [hkf, integral_congr_ae hpt, integral_const_mul, e3, hI, transForm, e1, e2]

lemma integral_add_of_left {μ : Measure Point} {Z F : Point → ℂ} (hZ : Integrable Z μ)
    (hZ0 : ∫ x, Z x ∂μ = 0) : ∫ x, (Z x + F x) ∂μ = ∫ x, F x ∂μ := by
  by_cases hF : Integrable F μ
  · rw [integral_add hZ hF, hZ0, zero_add]
  · have hZF : ¬ Integrable (fun x => Z x + F x) μ := fun h =>
      hF ((h.sub hZ).congr (ae_of_all _ fun x => by simp))
    rw [integral_undef hF, integral_undef hZF]

/-- The curl and gradient remainders integrate to zero: for a trial field `u` and Lipschitz `φ`, `h`,
`∫ [conj(curl u) φ − conj(u₀) ∂₁φ + conj(u₁) ∂₀φ + Σ_j conj(u_j) ∂_j h] = 0` over Ω. -/
theorem adj_remainder_zero {u : Field ℂ} (hu : VK.LipSol u) {φ h : Point → ℂ} {Kφ Kh : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hh : LipschitzWith Kh h) :
    Integrable (fun x => conj (VK.curlAt u x) * φ x - conj (u x 0) * partialD 1 φ x +
        conj (u x 1) * partialD 0 φ x + ∑ j : Idx, conj (u x j) * partialD j h x) dx ∧
    ∫ x, (conj (VK.curlAt u x) * φ x - conj (u x 0) * partialD 1 φ x +
        conj (u x 1) * partialD 0 φ x + ∑ j : Idx, conj (u x j) * partialD j h x) ∂dx = 0 := by
  obtain ⟨K0, hK0⟩ := hu.comp_lip 0
  obtain ⟨K1, hK1⟩ := hu.comp_lip 1
  have c0 := hu.comp_cpt 0
  have c1 := hu.comp_cpt 1
  have Ia := HQ.integrable_ibp hK1 c1 hφ 0
  have Ib := HQ.integrable_ibp hK0 c0 hφ 1
  have J0 := HQ.integrable_ibp hK0 c0 hh 0
  have J1 := HQ.integrable_ibp hK1 c1 hh 1
  have Za := HQ.ibp_zero hK1 c1 hφ 0
  have Zb := HQ.ibp_zero hK0 c0 hφ 1
  have Y0 := HQ.ibp_zero hK0 c0 hh 0
  have Y1 := HQ.ibp_zero hK1 c1 hh 1
  have hS := (Ia.sub Ib).add (J0.add J1)
  have e : (fun x => conj (VK.curlAt u x) * φ x - conj (u x 0) * partialD 1 φ x +
        conj (u x 1) * partialD 0 φ x + ∑ j : Idx, conj (u x j) * partialD j h x) =ᵐ[volume] fun x =>
      ((conj (partialD 0 (fun y => u y 1) x) * φ x + conj (u x 1) * partialD 0 φ x) -
        (conj (partialD 1 (fun y => u y 0) x) * φ x + conj (u x 0) * partialD 1 φ x)) +
      ((conj (partialD 0 (fun y => u y 0) x) * h x + conj (u x 0) * partialD 0 h x) +
        (conj (partialD 1 (fun y => u y 1) x) * h x + conj (u x 1) * partialD 1 h x)) := by
    filter_upwards [hu.ae_diff, ae_div_zero hu] with x hd hdiv
    rw [VK.partialD_comp hd 0 0, VK.partialD_comp hd 1 1, VK.partialD_comp hd 0 1,
      VK.partialD_comp hd 1 0]
    have hc : conj (partialD 0 u x 0) + conj (partialD 1 u x 1) = 0 := by
      rw [← map_add, hdiv, map_zero]
    simp only [Fin.sum_univ_two, VK.curlAt, map_sub]
    linear_combination (-h x) * hc
  have hplane : Integrable (fun x => conj (VK.curlAt u x) * φ x - conj (u x 0) * partialD 1 φ x +
      conj (u x 1) * partialD 0 φ x + ∑ j : Idx, conj (u x j) * partialD j h x) :=
    hS.congr e.symm
  refine ⟨hplane.mono_measure Measure.restrict_le_self, ?_⟩
  rw [dx, setIntegral_eq_integral_of_ae_compl_eq_zero ?_, integral_congr_ae e]
  · have s1 := integral_add (Ia.sub Ib) (J0.add J1)
    have s2 := integral_sub Ia Ib
    have s3 := integral_add J0 J1
    simp only [Pi.add_apply, Pi.sub_apply] at s1 s2 s3
    rw [s1, s2, s3, Za, Zb, Y0, Y1]
    simp
  · filter_upwards [ae_ne_circle] with x hx hxΩ
    have hlt : radius x < 1 := by
      simp only [Ω, mem_setOf_eq, not_lt] at hxΩ
      exact lt_of_le_of_ne hxΩ hx
    have h0 := hu.2.2.1 x hxΩ
    simp [VK.curlAt, VK.partialD_eq_zero_of_lt hu hlt, h0]

/-- **Order 0, adjoint side, from a pointwise identity and two Lipschitz statements.** With `b = transportField l`
a.e. on Ω, `φ` and `h` Lipschitz on the plane, and a.e. on Ω the pairing integrand of the adjoint convection
triple at `λ = l` equal to the curl/gradient remainder plus `−λ_c Σ_{i,j} conj(w_j) bᵢ (∂ᵢV_j + ∂_jVᵢ)`, the
adjoint case of `ConvZeroNear` holds at `l` for this `w`. -/
theorem convZero_adjoint {l : ℝ} {A : TrialData.TrialArchive} {k : Fin 2} (hk : k = 1) {n : Fin 6}
    {w : VK.TestSol κ₁} {b : Point → Idx → ℝ} (hb : ∀ᵐ x ∂dx, ∀ i, b x i = transportField l x i)
    {φ h : Point → ℂ} {Kφ Kh : ℝ≥0} (hφ : LipschitzWith Kφ φ) (hh : LipschitzWith Kh h)
    (hpt : ∀ᵐ x ∂dx, flatPair (convP (fieldAt l) true 0 (trialLap A k n) (trialDx A k n)
        (trialDt A k n)) w.val x =
      (conj (VK.curlAt w.val x) * φ x - conj (w.val x 0) * partialD 1 φ x +
        conj (w.val x 1) * partialD 0 φ x + ∑ j : Idx, conj (w.val x j) * partialD j h x) +
      -((LC : ℂ) * ∑ i : Idx, ∑ j : Idx, conj (w.val x j) * ((b x i : ℂ) *
        (partialD i (trialSol A k n).val x j + partialD j (trialSol A k n).val x i)))) :
    convLHS A (fieldAt l) k n 0 w =
      (LC : ℂ) * conj (transForm (transportField l) w (trialSol A k n)) := by
  have hkt : decide (k = 1) = true := by simp [hk]
  obtain ⟨hZi, hZ0⟩ := adj_remainder_zero w.lip hφ hh
  unfold convLHS
  rw [hkt, integral_congr_ae hpt, integral_add_of_left hZi hZ0, integral_neg,
    integral_const_mul, transForm, map_neg, ← integral_conj, mul_neg]
  congr 2
  refine integral_congr_ae (hb.mono fun x hx => ?_)
  simp only [hx, map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal, Fin.sum_univ_two]
  ring

/-- The data that give order 0 at `λ = l` (**BLOCKED** where used): for every side, trial and test field, a
representative `b` of `transportField l` on Ω with the Lipschitz products and the pointwise identity of
`convZero_direct` (direct side) or of `convZero_adjoint` (adjoint side). -/
def ConvZeroData (A : TrialData.TrialArchive) (l : ℝ) : Prop :=
  ∀ (k : Fin 2) (n : Fin 6) (w : VK.TestSol κ₁),
    (k ≠ 1 → ∃ (b : Point → Idx → ℝ) (K : Idx → Idx → ℝ≥0) (Kh : ℝ≥0),
      (∀ᵐ x ∂dx, ∀ i, b x i = transportField l x i) ∧
      (∀ i j, LipschitzWith (K i j) (fun x => (b x i : ℂ) * (trialSol A k n).val x j +
        (trialSol A k n).val x i * (b x j : ℂ))) ∧
      LipschitzWith Kh (fun x => ∑ i : Idx, (b x i : ℂ) * (trialSol A k n).val x i) ∧
      (∀ᵐ x ∂dx, flatPair (convP (fieldAt l) false 0 (trialLap A k n) (trialDx A k n)
        (trialDt A k n)) w.val x = (LC : ℂ) * ∑ j : Idx, conj (w.val x j) *
        ((∑ i : Idx, partialD i (fun y => (b y i : ℂ) * (trialSol A k n).val y j +
          (trialSol A k n).val y i * (b y j : ℂ)) x) -
        partialD j (fun y => ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x))) ∧
    (k = 1 → ∃ (b : Point → Idx → ℝ) (φ h : Point → ℂ) (Kφ Kh : ℝ≥0),
      (∀ᵐ x ∂dx, ∀ i, b x i = transportField l x i) ∧ LipschitzWith Kφ φ ∧ LipschitzWith Kh h ∧
      (∀ᵐ x ∂dx, flatPair (convP (fieldAt l) true 0 (trialLap A k n) (trialDx A k n)
        (trialDt A k n)) w.val x =
      (conj (VK.curlAt w.val x) * φ x - conj (w.val x 0) * partialD 1 φ x +
        conj (w.val x 1) * partialD 0 φ x + ∑ j : Idx, conj (w.val x j) * partialD j h x) +
      -((LC : ℂ) * ∑ i : Idx, ∑ j : Idx, conj (w.val x j) * ((b x i : ℂ) *
        (partialD i (trialSol A k n).val x j + partialD j (trialSol A k n).val x i)))))

theorem convZeroNear_of_data (A : TrialData.TrialArchive) (h : ∀ᶠ l in nhds LC, ConvZeroData A l) :
    ConvZeroNear A := by
  filter_upwards [h] with l hl
  intro k n w
  by_cases hk : k = 1
  · obtain ⟨b, φ, g, Kφ, Kh, hb, hφ, hg, hpt⟩ := (hl k n w).2 hk
    rw [if_pos hk]
    exact convZero_adjoint hk hb hφ hg hpt
  · obtain ⟨b, K, Kh, hb, hG, hh, hpt⟩ := (hl k n w).1 hk
    rw [if_neg hk]
    exact convZero_direct hk hb hG hh hpt

/-- **`ConvRep` with the fixed operators from the order-0 data near `λ_c` and differentiation under the
integral.** -/
theorem convRep_of_data (A : TrialData.TrialArchive) (h : ∀ᶠ l in nhds LC, ConvZeroData A l)
    (hD : ConvDiffInt A) : ConvRep A (baseTransport LC) convT₁ :=
  convRep_of_near A (convZeroNear_of_data A h) hD

end Stress
end Karman.Wake

#print axioms Karman.Wake.Stress.ibp_transport
#print axioms Karman.Wake.Stress.convZero_direct
#print axioms Karman.Wake.Stress.adj_remainder_zero
#print axioms Karman.Wake.Stress.convZero_adjoint
#print axioms Karman.Wake.Stress.convZeroNear_of_data
#print axioms Karman.Wake.Stress.convRep_of_data
