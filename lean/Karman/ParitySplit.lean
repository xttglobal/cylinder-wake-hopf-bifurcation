import Karman.LowWire

/-! # The parity split of V_κ under the reflection y ↦ −y

Spec `notes/lean/parity-split-spec.md`. The separation programs certify the rotated lower form of the centre
operator on the even and on the odd subspace of the reflection (x₁, x₂) ↦ (x₁, −x₂) separately; `Freq.lowCore`
(LowWire.lean) and `centreCore` (CentreBand.lean) state it on all of V_κ. This module joins the two.

0. Abstract (`Parity`): for a linear isometry equivalence J of a complex inner product space with J ∘ J = id,
   P_e = (1 + J)/2 and P_o = (1 − J)/2 are orthogonal projections onto the ±1 eigenspaces with P_e + P_o = 1; for T
   commuting with J, ⟪w, Tw⟫ = ⟪P_e w, T P_e w⟫ + ⟪P_o w, T P_o w⟫ (`inner_split`), and two lower forms on the
   eigenspaces join into one with Λ = (Λ_e ∘ P_e) ⊕ (Λ_o ∘ P_o) (`join_lower`, `norm_joinΛ_sq`).
1. The reflection of trial fields, (reflY f)(x) = (f₀(x₁, −x₂), −f₁(x₁, −x₂)): it preserves `LipSol`, the form of
   V_κ (`form_reflY`), and gives `reflT κ : TestSol κ ≃ₗᵢ[ℂ] TestSol κ` and its extension
   `reflV κ : Vκ κ ≃ₗᵢ[ℂ] Vκ κ`, both involutive.
2. `reflV` commutes with `gradOp`, `massOp`, and `transOp κ b` for b symmetric a.e. (`SymmY b`); instances:
   `Freq.baseTransportK κ l`, `Freq.centreK k`, `centreB`.
3. The splits of ⟪w, Tw⟫, ‖w‖², ‖γ w‖², ‖ι w‖² on V_κ.
4. `join_lower_Vκ`, and the lower-form clauses of `lowCore` and `centreCore` from the two parity forms
   (`lowCore_lower_of_parity`, `centreCore_lower_of_parity`).
-/

noncomputable section
namespace Karman.Wake
namespace VK
open MeasureTheory Set Filter UniformSpace
open scoped ComplexConjugate NNReal

/-! ## 0. The abstract split -/

namespace Parity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The even projection P_e = (1 + J)/2. -/
def pe (J : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ H + J.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The odd projection P_o = (1 − J)/2. -/
def po (J : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ H - J.toContinuousLinearEquiv.toContinuousLinearMap)

variable {J : H ≃ₗᵢ[ℂ] H}

lemma pe_apply (x : H) : pe J x = (2⁻¹ : ℂ) • (x + J x) := rfl

lemma po_apply (x : H) : po J x = (2⁻¹ : ℂ) • (x - J x) := rfl

lemma two_inv_smul_two (x : H) : (2⁻¹ : ℂ) • ((2 : ℂ) • x) = x := by
  rw [smul_smul]; norm_num

/-- For an involutive isometry, J is symmetric: ⟪J x, y⟫ = ⟪x, J y⟫. -/
theorem inner_J_left (hJ : ∀ x, J (J x) = x) (x y : H) : inner ℂ (J x) y = inner ℂ x (J y) := by
  calc inner ℂ (J x) y = inner ℂ (J (J x)) (J y) := (J.inner_map_map (J x) y).symm
    _ = inner ℂ x (J y) := by rw [hJ]

theorem pe_add_po (x : H) : pe J x + po J x = x := by
  rw [pe_apply, po_apply, ← smul_add]
  have e : (x + J x) + (x - J x) = (2 : ℂ) • x := by rw [two_smul]; abel
  rw [e, two_inv_smul_two]

theorem J_pe (hJ : ∀ x, J (J x) = x) (x : H) : J (pe J x) = pe J x := by
  rw [pe_apply, map_smul, map_add, hJ, add_comm]

theorem J_po (hJ : ∀ x, J (J x) = x) (x : H) : J (po J x) = -po J x := by
  rw [po_apply, map_smul, map_sub, hJ, ← smul_neg, neg_sub]

theorem pe_of_even {w : H} (h : J w = w) : pe J w = w := by
  rw [pe_apply, h, ← two_smul ℂ w, two_inv_smul_two]

theorem po_of_even {w : H} (h : J w = w) : po J w = 0 := by
  rw [po_apply, h, sub_self, smul_zero]

theorem po_of_odd {w : H} (h : J w = -w) : po J w = w := by
  rw [po_apply, h, sub_neg_eq_add, ← two_smul ℂ w, two_inv_smul_two]

theorem pe_of_odd {w : H} (h : J w = -w) : pe J w = 0 := by
  rw [pe_apply, h, add_neg_cancel, smul_zero]

/-- The range of P_e is the +1 eigenspace. -/
theorem pe_eq_self_iff (hJ : ∀ x, J (J x) = x) (w : H) : pe J w = w ↔ J w = w :=
  ⟨fun h => h ▸ J_pe hJ w, pe_of_even⟩

/-- The range of P_o is the −1 eigenspace. -/
theorem po_eq_self_iff (hJ : ∀ x, J (J x) = x) (w : H) : po J w = w ↔ J w = -w :=
  ⟨fun h => h ▸ J_po hJ w, po_of_odd⟩

theorem pe_pe (hJ : ∀ x, J (J x) = x) (x : H) : pe J (pe J x) = pe J x := pe_of_even (J_pe hJ x)

theorem po_po (hJ : ∀ x, J (J x) = x) (x : H) : po J (po J x) = po J x := po_of_odd (J_po hJ x)

theorem pe_po (hJ : ∀ x, J (J x) = x) (x : H) : pe J (po J x) = 0 := pe_of_odd (J_po hJ x)

theorem po_pe (hJ : ∀ x, J (J x) = x) (x : H) : po J (pe J x) = 0 := po_of_even (J_pe hJ x)

lemma conj_two_inv : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]

/-- P_e is self-adjoint. -/
theorem inner_pe_left (hJ : ∀ x, J (J x) = x) (x y : H) : inner ℂ (pe J x) y = inner ℂ x (pe J y) := by
  rw [pe_apply, pe_apply, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_J_left hJ, conj_two_inv]

/-- P_o is self-adjoint. -/
theorem inner_po_left (hJ : ∀ x, J (J x) = x) (x y : H) : inner ℂ (po J x) y = inner ℂ x (po J y) := by
  rw [po_apply, po_apply, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_J_left hJ, conj_two_inv]

/-- Cross term, even–odd. -/
theorem inner_cross_eo (hJ : ∀ x, J (J x) = x) (T : H →L[ℂ] H) (hT : ∀ x, J (T x) = T (J x))
    {a b : H} (ha : J a = a) (hb : J b = -b) : inner ℂ a (T b) = 0 := by
  have h : inner ℂ a (T b) = -inner ℂ a (T b) := by
    calc inner ℂ a (T b) = inner ℂ (J a) (T b) := by rw [ha]
      _ = inner ℂ a (J (T b)) := inner_J_left hJ a (T b)
      _ = inner ℂ a (T (J b)) := by rw [hT]
      _ = -inner ℂ a (T b) := by rw [hb, map_neg, inner_neg_right]
  linear_combination h / 2

/-- Cross term, odd–even. -/
theorem inner_cross_oe (hJ : ∀ x, J (J x) = x) (T : H →L[ℂ] H) (hT : ∀ x, J (T x) = T (J x))
    {a b : H} (ha : J a = -a) (hb : J b = b) : inner ℂ a (T b) = 0 := by
  have h : inner ℂ a (T b) = -inner ℂ a (T b) := by
    calc inner ℂ a (T b) = inner ℂ (-(J a)) (T b) := by rw [ha, neg_neg]
      _ = -inner ℂ (J a) (T b) := inner_neg_left _ _
      _ = -inner ℂ a (J (T b)) := by rw [inner_J_left hJ]
      _ = -inner ℂ a (T b) := by rw [hT, hb]
  linear_combination h / 2

/-- **The split of the form.** For T commuting with J, ⟪w, Tw⟫ = ⟪P_e w, T P_e w⟫ + ⟪P_o w, T P_o w⟫. -/
theorem inner_split (hJ : ∀ x, J (J x) = x) (T : H →L[ℂ] H) (hT : ∀ x, J (T x) = T (J x)) (w : H) :
    inner ℂ w (T w) = inner ℂ (pe J w) (T (pe J w)) + inner ℂ (po J w) (T (po J w)) := by
  have e := pe_add_po (J := J) w
  have h1 := inner_cross_eo hJ T hT (J_pe hJ w) (J_po hJ w)
  have h2 := inner_cross_oe hJ T hT (J_po hJ w) (J_pe hJ w)
  conv_lhs => rw [← e]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2]
  ring

/-- ‖w‖² = ‖P_e w‖² + ‖P_o w‖². -/
theorem norm_sq_split (hJ : ∀ x, J (J x) = x) (w : H) : ‖w‖ ^ 2 = ‖pe J w‖ ^ 2 + ‖po J w‖ ^ 2 := by
  have h := inner_split hJ (ContinuousLinearMap.id ℂ H) (fun _ => rfl) w
  simp only [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-- ‖G w‖² = ‖G P_e w‖² + ‖G P_o w‖² whenever ⟪x, A x⟫ = ⟪G x, G x⟫ for an A commuting with J. -/
theorem norm_sq_split_of {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (hJ : ∀ x, J (J x) = x) (A : H →L[ℂ] H) (hA : ∀ x, J (A x) = A (J x)) (G : H → K)
    (hG : ∀ x, inner ℂ x (A x) = inner ℂ (G x) (G x)) (w : H) :
    ‖G w‖ ^ 2 = ‖G (pe J w)‖ ^ 2 + ‖G (po J w)‖ ^ 2 := by
  have h := inner_split hJ A hA w
  rw [hG, hG, hG, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-! ### Appending rows -/

/-- (p, q) ↦ `Fin.append p q`, from ℂ^m × ℂ^n to ℂ^{m+n}. -/
def appendL (m n : ℕ) :
    (EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (m + n)) where
  toFun p := WithLp.toLp 2 (Fin.append (fun i => p.1 i) (fun j => p.2 j))
  map_add' p q := by
    ext i
    induction i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
  map_smul' c p := by
    ext i
    induction i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]

theorem norm_appendL_sq {m n : ℕ} (p : EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin n)) :
    ‖appendL m n p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  simp [appendL, Fin.append_left, Fin.append_right]

variable (J) in
/-- The joined rows Λ = (Λ_e ∘ P_e) ⊕ (Λ_o ∘ P_o). -/
def joinΛ {ne no : ℕ} (Λe : H →L[ℂ] EuclideanSpace ℂ (Fin ne))
    (Λo : H →L[ℂ] EuclideanSpace ℂ (Fin no)) : H →L[ℂ] EuclideanSpace ℂ (Fin (ne + no)) :=
  (LinearMap.toContinuousLinearMap (appendL ne no)).comp ((Λe.comp (pe J)).prod (Λo.comp (po J)))

/-- ‖Λ w‖² = ‖Λ_e P_e w‖² + ‖Λ_o P_o w‖². -/
theorem norm_joinΛ_sq {ne no : ℕ} (Λe : H →L[ℂ] EuclideanSpace ℂ (Fin ne))
    (Λo : H →L[ℂ] EuclideanSpace ℂ (Fin no)) (w : H) :
    ‖joinΛ J Λe Λo w‖ ^ 2 = ‖Λe (pe J w)‖ ^ 2 + ‖Λo (po J w)‖ ^ 2 := by
  rw [joinΛ, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', norm_appendL_sq]
  rfl

/-- **Joining two parity lower forms.** If Q splits over P_e, P_o, and Q w ≤ Re(d⟪w, Tw⟫) + ‖Λ_e w‖² on the
+1 eigenspace and Q w ≤ Re(d⟪w, Tw⟫) + ‖Λ_o w‖² on the −1 eigenspace, with T commuting with J, then
Q w ≤ Re(d⟪w, Tw⟫) + ‖Λ w‖² for all w, Λ = `joinΛ J Λe Λo`. -/
theorem join_lower (hJ : ∀ x, J (J x) = x) (T : H →L[ℂ] H) (hT : ∀ x, J (T x) = T (J x)) (d : ℂ)
    (Q : H → ℝ) (hQ : ∀ w, Q w = Q (pe J w) + Q (po J w)) {ne no : ℕ}
    (Λe : H →L[ℂ] EuclideanSpace ℂ (Fin ne)) (Λo : H →L[ℂ] EuclideanSpace ℂ (Fin no))
    (he : ∀ w, J w = w → Q w ≤ (d * inner ℂ w (T w)).re + ‖Λe w‖ ^ 2)
    (ho : ∀ w, J w = -w → Q w ≤ (d * inner ℂ w (T w)).re + ‖Λo w‖ ^ 2) (w : H) :
    Q w ≤ (d * inner ℂ w (T w)).re + ‖joinΛ J Λe Λo w‖ ^ 2 := by
  have h1 := he (pe J w) (J_pe hJ w)
  have h2 := ho (po J w) (J_po hJ w)
  rw [hQ w, inner_split hJ T hT w, mul_add, Complex.add_re, norm_joinΛ_sq]
  linarith

end Parity

/-! ## 1. The reflection of the plane and of trial fields -/

/-- The reflection (x₁, x₂) ↦ (x₁, −x₂). -/
def rYL : Point ≃L[ℝ] Point := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)

@[simp] lemma rYL_apply (x : Point) : rYL x = (x.1, -x.2) := rfl

lemma rYL_rYL (x : Point) : rYL (rYL x) = x := by simp

lemma radius_rYL (x : Point) : radius (rYL x) = radius x := by simp [radius]

lemma rYL_mem_Ω {x : Point} : rYL x ∈ Ω ↔ x ∈ Ω := by
  show 1 < radius (rYL x) ↔ 1 < radius x
  rw [radius_rYL]

lemma rYL_preimage_Ω : rYL ⁻¹' Ω = Ω := Set.ext fun _ => rYL_mem_Ω

lemma memb_rYL : MeasurableEmbedding rYL := rYL.toHomeomorph.measurableEmbedding

lemma mp_rYL : MeasurePreserving rYL volume volume := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  have e : (⇑rYL : Point → Point) = Prod.map id Neg.neg := by funext x; rfl
  rw [e, Measure.volume_eq_prod]
  exact h

/-- The reflection preserves dx = Lebesgue measure on Ω. -/
lemma mp_rYL_dx : MeasurePreserving rYL dx dx := by
  have h := mp_rYL.restrict_preimage isOpen_Ω.measurableSet
  rw [rYL_preimage_Ω] at h
  exact h

lemma integral_comp_rYL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Point → E) :
    ∫ x, g (rYL x) ∂dx = ∫ x, g x ∂dx :=
  mp_rYL_dx.integral_comp memb_rYL g

lemma ae_comp_rYL {p : Point → Prop} (h : ∀ᵐ x ∂dx, p x) : ∀ᵐ x ∂dx, p (rYL x) :=
  mp_rYL_dx.quasiMeasurePreserving.ae h

/-- The sign of the k-th component under the reflection: +1 for k = 0, −1 for k = 1. -/
def ySgn (k : Idx) : ℂ := if k = 0 then 1 else -1

@[simp] lemma ySgn_zero : ySgn 0 = 1 := by simp [ySgn]
@[simp] lemma ySgn_one : ySgn 1 = -1 := by simp [ySgn]

lemma ySgn_mul_self (k : Idx) : ySgn k * ySgn k = 1 := by
  revert k; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp

/-- v ↦ (v₀, −v₁) on ℂ², ℝ-linear. -/
def ySgnLin : (Idx → ℂ) →ₗ[ℝ] (Idx → ℂ) where
  toFun v k := ySgn k * v k
  map_add' v w := by funext k; simp only [Pi.add_apply, mul_add]
  map_smul' r v := by
    funext k
    simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
    ring

/-- v ↦ (v₀, −v₁), as a continuous linear equivalence over ℝ. -/
def ySgnE : (Idx → ℂ) ≃L[ℝ] (Idx → ℂ) :=
  (LinearEquiv.ofInvolutive ySgnLin (fun v => by
    funext k
    show ySgn k * (ySgn k * v k) = v k
    rw [← mul_assoc, ySgn_mul_self, one_mul])).toContinuousLinearEquiv

@[simp] lemma ySgnE_apply (v : Idx → ℂ) (k : Idx) : ySgnE v k = ySgn k * v k := rfl

/-- The reflection of a field: (reflY f)(x) = (f₀(x₁, −x₂), −f₁(x₁, −x₂)). -/
def reflY (f : Field ℂ) : Field ℂ := fun x => ySgnE (f (rYL x))

lemma reflY_apply (f : Field ℂ) (x : Point) (k : Idx) : reflY f x k = ySgn k * f (rYL x) k := rfl

/-- The explicit form of the spec. -/
lemma reflY_eq (f : Field ℂ) (x : Point) (k : Idx) :
    reflY f x k = if k = 0 then f (x.1, -x.2) 0 else -f (x.1, -x.2) 1 := by
  revert k; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [reflY_apply]

lemma reflY_reflY (f : Field ℂ) : reflY (reflY f) = f := by
  funext x k
  rw [reflY_apply, reflY_apply, rYL_rYL, ← mul_assoc, ySgn_mul_self, one_mul]

lemma fderiv_reflY (f : Field ℂ) (x : Point) :
    fderiv ℝ (reflY f) x = (ySgnE : (Idx → ℂ) →L[ℝ] (Idx → ℂ)).comp
      ((fderiv ℝ f (rYL x)).comp (rYL : Point →L[ℝ] Point)) := by
  have e : reflY f = ySgnE ∘ (f ∘ rYL) := rfl
  rw [e, ySgnE.comp_fderiv, rYL.comp_right_fderiv]

lemma rYL_axis0 : rYL (axis 0) = axis 0 := by simp [axis]
lemma rYL_axis1 : rYL (axis 1) = -axis 1 := by simp [axis]

/-- ∂ᵢ(reflY f)ₖ(x) = s_k s_i (∂ᵢfₖ)(x₁, −x₂), at every point (s₀ = 1, s₁ = −1). -/
lemma partialD_reflY (f : Field ℂ) (i k : Idx) (x : Point) :
    partialD i (reflY f) x k = ySgn k * (ySgn i * partialD i f (rYL x) k) := by
  unfold partialD
  rw [fderiv_reflY]
  revert i; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, rYL_axis0, ySgnE_apply,
      ySgn_zero, one_mul]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, rYL_axis1, map_neg,
      ySgnE_apply, Pi.neg_apply, ySgn_one]
    ring

/-- The reflection of a trial field is a trial field. -/
lemma LipSol.reflY {f : Field ℂ} (hf : LipSol f) : LipSol (reflY f) := by
  obtain ⟨C, hC⟩ := hf.1
  refine ⟨⟨_, (ySgnE : (Idx → ℂ) →L[ℝ] (Idx → ℂ)).lipschitz.comp
    (hC.comp (rYL : Point →L[ℝ] Point).lipschitz)⟩, ?_, ?_, ?_⟩
  · exact (hf.2.1.comp_homeomorph rYL.toHomeomorph).comp_left (map_zero ySgnE)
  · intro x hx
    have h : rYL x ∉ Ω := fun h => hx (rYL_mem_Ω.1 h)
    show ySgnE (f (rYL x)) = 0
    rw [hf.2.2.1 _ h, map_zero]
  · filter_upwards [ae_comp_rYL hf.2.2.2] with x hx
    rw [partialD_reflY, partialD_reflY]
    simp only [ySgn_zero, ySgn_one, one_mul]
    linear_combination hx

/-- The pointwise integrand of the form is reflected. -/
lemma jet_reflY (κ : ℝ) (f g : Field ℂ) (x : Point) :
    jet κ (reflY f) (reflY g) x = jet κ f g (rYL x) := by
  simp only [jet, Fin.sum_univ_two, partialD_reflY, reflY_apply, ySgn_zero, ySgn_one, map_mul,
    map_neg, map_one]
  ring

/-- The form of V_κ is invariant under the reflection. -/
lemma form_reflY (κ : ℝ) (f g : Field ℂ) : form κ (reflY f) (reflY g) = form κ f g := by
  unfold form
  calc ∫ x, jet κ (reflY f) (reflY g) x ∂dx = ∫ x, jet κ f g (rYL x) ∂dx :=
        integral_congr_ae (ae_of_all _ (jet_reflY κ f g))
    _ = ∫ x, jet κ f g x ∂dx := integral_comp_rYL _

variable (κ : ℝ)

/-- The reflection on the trial fields, as a ℂ-linear map. -/
def reflTₗ : TestSol κ →ₗ[ℂ] TestSol κ where
  toFun u := TestSol.mk κ (reflY u.val) u.lip.reflY
  map_add' u v := TestSol.ext (by
    funext x k
    simp only [TestSol.val_mk, TestSol.val_add, Pi.add_apply, reflY_apply, mul_add])
  map_smul' c u := TestSol.ext (by
    funext x k
    simp only [TestSol.val_mk, TestSol.val_smul, Pi.smul_apply, smul_eq_mul, reflY_apply,
      RingHom.id_apply]
    ring)

@[simp] lemma reflTₗ_val (u : TestSol κ) : (reflTₗ κ u).val = reflY u.val := rfl

lemma reflTₗ_invol : Function.Involutive (reflTₗ κ) := fun u =>
  TestSol.ext (by rw [reflTₗ_val, reflTₗ_val, reflY_reflY])

variable [Fact (0 < κ)]

lemma inner_reflTₗ (u v : TestSol κ) : inner ℂ (reflTₗ κ u) (reflTₗ κ v) = inner ℂ u v := by
  rw [inner_eq κ, inner_eq κ, reflTₗ_val, reflTₗ_val, form_reflY]

/-- **The reflection on the trial fields**: a linear isometry equivalence of `TestSol κ`. -/
def reflT : TestSol κ ≃ₗᵢ[ℂ] TestSol κ :=
  { LinearEquiv.ofInvolutive (reflTₗ κ) (reflTₗ_invol κ) with
    norm_map' := fun u => ((reflTₗ κ).isometryOfInner (inner_reflTₗ κ)).norm_map u }

@[simp] lemma reflT_val (u : TestSol κ) : (reflT κ u).val = reflY u.val := rfl

theorem reflT_reflT (u : TestSol κ) : reflT κ (reflT κ u) = u := reflTₗ_invol κ u

/-- The extension of `reflT κ` to the completion, as a continuous linear map. -/
def reflV₀ : Vκ κ →L[ℂ] Vκ κ :=
  ContinuousLinearMap.extend
    ((Completion.toComplL : TestSol κ →L[ℂ] Completion (TestSol κ)).comp
      (reflT κ).toContinuousLinearEquiv.toContinuousLinearMap)
    (Completion.toComplL : TestSol κ →L[ℂ] Completion (TestSol κ))

lemma reflV₀_toVκ (u : TestSol κ) : reflV₀ κ (toVκ κ u) = toVκ κ (reflT κ u) := by
  have h := ContinuousLinearMap.extend_eq
    ((Completion.toComplL : TestSol κ →L[ℂ] Completion (TestSol κ)).comp
      (reflT κ).toContinuousLinearEquiv.toContinuousLinearMap) Forms.dense_coe Forms.inducing_coe u
  simp only [Completion.coe_toComplL, ContinuousLinearMap.comp_apply] at h
  exact h

lemma norm_reflV₀ (x : Vκ κ) : ‖reflV₀ κ x‖ = ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    change ‖reflV₀ κ (toVκ κ u)‖ = ‖toVκ κ u‖
    rw [reflV₀_toVκ, norm_toVκ, norm_toVκ, LinearIsometryEquiv.norm_map]

lemma reflV₀_invol : Function.Involutive (reflV₀ κ) := by
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    change reflV₀ κ (reflV₀ κ (toVκ κ u)) = toVκ κ u
    rw [reflV₀_toVκ, reflV₀_toVκ, reflT_reflT]

/-- **The reflection on V_κ**: a linear isometry equivalence, extending `reflT κ`. -/
def reflV : Vκ κ ≃ₗᵢ[ℂ] Vκ κ :=
  { LinearEquiv.ofInvolutive (reflV₀ κ).toLinearMap (reflV₀_invol κ) with
    norm_map' := norm_reflV₀ κ }

theorem reflV_toVκ (u : TestSol κ) : reflV κ (toVκ κ u) = toVκ κ (reflT κ u) := reflV₀_toVκ κ u

/-- `reflV κ` is an involution. -/
theorem reflV_reflV (x : Vκ κ) : reflV κ (reflV κ x) = x := reflV₀_invol κ x

/-! ## 2. Commutation -/

/-- T commutes with the reflection. -/
def Commutes (T : Vκ κ →L[ℂ] Vκ κ) : Prop := ∀ x, reflV κ (T x) = T (reflV κ x)

variable {κ}

theorem Commutes.add {T S : Vκ κ →L[ℂ] Vκ κ} (hT : Commutes κ T) (hS : Commutes κ S) :
    Commutes κ (T + S) := fun x => by
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, map_add, hT x, hS x]

theorem Commutes.smul {T : Vκ κ →L[ℂ] Vκ κ} (hT : Commutes κ T) (c : ℂ) : Commutes κ (c • T) :=
  fun x => by rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul, hT x]

variable (κ)

/-- Commutation from the trial fields. -/
theorem commutes_of_trial (T : Vκ κ →L[ℂ] Vκ κ)
    (h : ∀ z u : TestSol κ, inner ℂ (toVκ κ (reflT κ z)) (T (toVκ κ u)) =
      inner ℂ (toVκ κ z) (T (toVκ κ (reflT κ u)))) : Commutes κ T := by
  intro v
  refine ext_inner_left ℂ fun w => ?_
  rw [← Parity.inner_J_left (reflV_reflV κ)]
  induction w using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((reflV κ).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)
  | ih z =>
    induction v using Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_const.inner T.continuous)
        (continuous_const.inner (T.continuous.comp (reflV κ).continuous))
    | ih u =>
      change inner ℂ (reflV κ (toVκ κ z)) (T (toVκ κ u)) =
        inner ℂ (toVκ κ z) (T (reflV κ (toVκ κ u)))
      rw [reflV_toVκ, reflV_toVκ]
      exact h z u

/-- `gradOp κ` commutes with the reflection. -/
theorem commutes_gradOp : Commutes κ (gradOp κ) := by
  refine commutes_of_trial κ _ fun z u => ?_
  rw [inner_gradOp_toVκ, inner_gradOp_toVκ, reflT_val, reflT_val]
  conv_rhs => rw [← integral_comp_rYL]
  congr 1
  funext x
  simp only [partialD_reflY, rYL_rYL, Fin.sum_univ_two, ySgn_zero, ySgn_one, map_mul, map_neg, map_one]
  ring

/-- `massOp κ` commutes with the reflection. -/
theorem commutes_massOp : Commutes κ (massOp κ) := by
  refine commutes_of_trial κ _ fun z u => ?_
  rw [inner_massOp_toVκ, inner_massOp_toVκ, reflT_val, reflT_val]
  conv_rhs => rw [← integral_comp_rYL]
  congr 1
  funext x
  simp only [reflY_apply, rYL_rYL, Fin.sum_univ_two, ySgn_zero, ySgn_one, map_mul, map_neg, map_one]
  ring

/-- A transport field symmetric under the reflection: b₀(x₁, −x₂) = b₀(x), b₁(x₁, −x₂) = −b₁(x), dx-a.e. -/
def SymmY (b : Point → Idx → ℝ) : Prop :=
  ∀ᵐ x ∂dx, b (x.1, -x.2) 0 = b x 0 ∧ b (x.1, -x.2) 1 = -b x 1

/-- **`transOp κ b` commutes with the reflection for b symmetric.** -/
theorem commutes_transOp (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    (hs : SymmY b) : Commutes κ (transOp κ b hb B hB) := by
  refine commutes_of_trial κ _ fun z u => ?_
  rw [inner_transOp_toVκ, inner_transOp_toVκ, reflT_val, reflT_val]
  conv_rhs => rw [← integral_comp_rYL]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  obtain ⟨h0, h1⟩ := hx
  have h0' : b (rYL x) 0 = b x 0 := h0
  have h1' : b (rYL x) 1 = -b x 1 := h1
  simp only [partialD_reflY, reflY_apply, rYL_rYL, Fin.sum_univ_two, ySgn_zero, ySgn_one, map_mul,
    map_neg, map_one, h0', h1', Complex.ofReal_neg]
  ring

/-- The base transport field e₁ + C_l is symmetric (`base_symmetry`; the axis x₂ = 0 and the seams are null). -/
theorem symmY_transportField (l : ℝ) : SymmY (transportField l) := by
  have hoff : ∀ᵐ x ∂dx, x.2 ≠ 0 :=
    ae_restrict_of_ae <| (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae
      ((volume : Measure ℝ).ae_ne 0)
  have h1 : ∀ᵐ x ∂dx, baseField l x = baseFlow l x := ae_restrict_of_ae (baseField_ae_eq l)
  have h2 : ∀ᵐ x ∂dx, baseField l (rYL x) = baseFlow l (rYL x) := ae_comp_rYL h1
  filter_upwards [hoff, h1, h2] with x hx e1 e2
  obtain ⟨s0, s1⟩ := base_symmetry l x hx
  have e2' : baseField l (x.1, -x.2) = baseFlow l (x.1, -x.2) := e2
  refine ⟨?_, ?_⟩
  · show e₁ 0 + baseField l (x.1, -x.2) 0 = e₁ 0 + baseField l x 0
    rw [e2', e1, s0]
  · show e₁ 1 + baseField l (x.1, -x.2) 1 = -(e₁ 1 + baseField l x 1)
    rw [e2', e1, s1]
    simp [e₁]

/-- The base transport block 𝒯(e₁ + C_l) commutes with the reflection. -/
theorem commutes_baseTransportK (l : ℝ) : Commutes κ (Freq.baseTransportK κ l) :=
  commutes_transOp κ _ _ _ _ (symmY_transportField l)

/-- The frequency-k centre operator commutes with the reflection. -/
theorem commutes_centreK (k : ℕ) : Commutes (Freq.kapK k) (Freq.centreK k) := by
  unfold Freq.centreK
  exact ((commutes_gradOp _).add ((commutes_massOp _).smul _)).add
    ((commutes_baseTransportK _ _).smul _)

/-- The k = 1 centre operator `centreB` commutes with the reflection. -/
theorem commutes_centreB : Commutes (rotKappa 1) centreB := by
  unfold centreB baseTransport
  exact ((commutes_gradOp _).add ((commutes_massOp _).smul _)).add
    ((commutes_transOp _ _ _ _ _ (symmY_transportField LC)).smul _)

/-! ## 3. The splits on V_κ -/

/-- The even projection on V_κ. -/
abbrev Pe : Vκ κ →L[ℂ] Vκ κ := Parity.pe (reflV κ)
/-- The odd projection on V_κ. -/
abbrev Po : Vκ κ →L[ℂ] Vκ κ := Parity.po (reflV κ)

theorem Pe_add_Po (w : Vκ κ) : Pe κ w + Po κ w = w := Parity.pe_add_po w

theorem inner_splitV (T : Vκ κ →L[ℂ] Vκ κ) (hT : Commutes κ T) (w : Vκ κ) :
    inner ℂ w (T w) = inner ℂ (Pe κ w) (T (Pe κ w)) + inner ℂ (Po κ w) (T (Po κ w)) :=
  Parity.inner_split (reflV_reflV κ) T hT w

theorem norm_sq_splitV (w : Vκ κ) : ‖w‖ ^ 2 = ‖Pe κ w‖ ^ 2 + ‖Po κ w‖ ^ 2 :=
  Parity.norm_sq_split (reflV_reflV κ) w

theorem γ_sq_split (w : Vκ κ) : ‖γ κ w‖ ^ 2 = ‖γ κ (Pe κ w)‖ ^ 2 + ‖γ κ (Po κ w)‖ ^ 2 :=
  Parity.norm_sq_split_of (reflV_reflV κ) (gradOp κ) (commutes_gradOp κ) (γ κ)
    (fun x => inner_gradOp κ x x) w

theorem ι_sq_split (w : Vκ κ) : ‖ι κ w‖ ^ 2 = ‖ι κ (Pe κ w)‖ ^ 2 + ‖ι κ (Po κ w)‖ ^ 2 :=
  Parity.norm_sq_split_of (reflV_reflV κ) (massOp κ) (commutes_massOp κ) (ι κ)
    (fun x => inner_massOp κ x x) w

/-! ## 4. Joining two parity lower forms on V_κ -/

/-- **The joined lower form on V_κ.** -/
theorem join_lower_Vκ (T : Vκ κ →L[ℂ] Vκ κ) (hT : Commutes κ T) (d : ℂ) (C a b : ℝ) {ne no : ℕ}
    (Λe : Vκ κ →L[ℂ] EuclideanSpace ℂ (Fin ne)) (Λo : Vκ κ →L[ℂ] EuclideanSpace ℂ (Fin no))
    (he : ∀ w, reflV κ w = w → C * ‖w‖ ^ 2 + a * ‖γ κ w‖ ^ 2 + b * ‖ι κ w‖ ^ 2 ≤
      (d * inner ℂ w (T w)).re + ‖Λe w‖ ^ 2)
    (ho : ∀ w, reflV κ w = -w → C * ‖w‖ ^ 2 + a * ‖γ κ w‖ ^ 2 + b * ‖ι κ w‖ ^ 2 ≤
      (d * inner ℂ w (T w)).re + ‖Λo w‖ ^ 2) (w : Vκ κ) :
    C * ‖w‖ ^ 2 + a * ‖γ κ w‖ ^ 2 + b * ‖ι κ w‖ ^ 2 ≤
      (d * inner ℂ w (T w)).re + ‖Parity.joinΛ (reflV κ) Λe Λo w‖ ^ 2 :=
  Parity.join_lower (reflV_reflV κ) T hT d
    (fun w => C * ‖w‖ ^ 2 + a * ‖γ κ w‖ ^ 2 + b * ‖ι κ w‖ ^ 2)
    (fun w => by
      show C * ‖w‖ ^ 2 + a * ‖γ κ w‖ ^ 2 + b * ‖ι κ w‖ ^ 2 =
        (C * ‖Pe κ w‖ ^ 2 + a * ‖γ κ (Pe κ w)‖ ^ 2 + b * ‖ι κ (Pe κ w)‖ ^ 2) +
        (C * ‖Po κ w‖ ^ 2 + a * ‖γ κ (Po κ w)‖ ^ 2 + b * ‖ι κ (Po κ w)‖ ^ 2)
      rw [norm_sq_splitV κ w, γ_sq_split κ w, ι_sq_split κ w]
      ring)
    Λe Λo he ho w

/-- **The lower-form clause of `Freq.lowCore` from the two parity forms.** -/
theorem lowCore_lower_of_parity (k : ℕ) {ne no : ℕ}
    (Λe : Freq.HSK k →L[ℂ] EuclideanSpace ℂ (Fin ne)) (Λo : Freq.HSK k →L[ℂ] EuclideanSpace ℂ (Fin no))
    (he : ∀ w, reflV (Freq.kapK k) w = w →
      ((5404319552844595/18014398509481984:ℝ) - rotGamma k) * ‖w‖ ^ 2 + 0.0099 * Freq.gK k w ^ 2 +
        0.0039 * Freq.mK k w ^ 2 ≤ (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re + ‖Λe w‖ ^ 2)
    (ho : ∀ w, reflV (Freq.kapK k) w = -w →
      ((5404319552844595/18014398509481984:ℝ) - rotGamma k) * ‖w‖ ^ 2 + 0.0099 * Freq.gK k w ^ 2 +
        0.0039 * Freq.mK k w ^ 2 ≤ (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re + ‖Λo w‖ ^ 2) :
    ∀ w, ((5404319552844595/18014398509481984:ℝ) - rotGamma k) * ‖w‖ ^ 2 + 0.0099 * Freq.gK k w ^ 2 +
        0.0039 * Freq.mK k w ^ 2 ≤ (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re +
          ‖Parity.joinΛ (reflV (Freq.kapK k)) Λe Λo w‖ ^ 2 :=
  fun w => join_lower_Vκ (Freq.kapK k) (Freq.centreK k) (commutes_centreK k) (Freq.dRotK k) _ _ _
    Λe Λo he ho w

/-- **The lower-form clause of `centreCore centreB` from the two parity forms.** -/
theorem centreCore_lower_of_parity {ne no : ℕ}
    (Λe : E₁ →L[ℂ] EuclideanSpace ℂ (Fin ne)) (Λo : E₁ →L[ℂ] EuclideanSpace ℂ (Fin no))
    (he : ∀ w, reflV (rotKappa 1) w = w →
      ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 + 0.026 * gSemi w ^ 2 +
        0.0075 * mSemi w ^ 2 ≤ (dRot * inner ℂ w (centreB w)).re + ‖Λe w‖ ^ 2)
    (ho : ∀ w, reflV (rotKappa 1) w = -w →
      ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 + 0.026 * gSemi w ^ 2 +
        0.0075 * mSemi w ^ 2 ≤ (dRot * inner ℂ w (centreB w)).re + ‖Λo w‖ ^ 2) :
    ∀ w, ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 + 0.026 * gSemi w ^ 2 +
        0.0075 * mSemi w ^ 2 ≤ (dRot * inner ℂ w (centreB w)).re +
          ‖Parity.joinΛ (reflV (rotKappa 1)) Λe Λo w‖ ^ 2 :=
  fun w => join_lower_Vκ (rotKappa 1) centreB commutes_centreB dRot _ _ _ Λe Λo he ho w

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.Parity.inner_split
#print axioms Karman.Wake.VK.Parity.norm_joinΛ_sq
#print axioms Karman.Wake.VK.Parity.join_lower
#print axioms Karman.Wake.VK.LipSol.reflY
#print axioms Karman.Wake.VK.reflT
#print axioms Karman.Wake.VK.reflV
#print axioms Karman.Wake.VK.reflV_reflV
#print axioms Karman.Wake.VK.commutes_gradOp
#print axioms Karman.Wake.VK.commutes_massOp
#print axioms Karman.Wake.VK.commutes_transOp
#print axioms Karman.Wake.VK.commutes_centreK
#print axioms Karman.Wake.VK.commutes_centreB
#print axioms Karman.Wake.VK.γ_sq_split
#print axioms Karman.Wake.VK.ι_sq_split
#print axioms Karman.Wake.VK.join_lower_Vκ
#print axioms Karman.Wake.VK.lowCore_lower_of_parity
#print axioms Karman.Wake.VK.centreCore_lower_of_parity
