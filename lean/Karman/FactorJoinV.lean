import Karman.FactorClause

/-! # Joining the two parity factorisations with a stream part (k = 2 … 11)

`notes/lean/factorisation-spec.md` §§1, 6 and `notes/lean/factorisation/stream-briefs.md`. At k = 2…11 the separation
certificate of each parity carries a stream field v as well as the stress T: for the row vector (a, ±a) of the joined
rows Λ w = (Λ₀ w, Λ₀ (J w)) there are v (in the matching eigenspace of J) and T with
  ⟪a, Λ₀ w⟫ ± ⟪a, Λ₀ (J w)⟫ − ⟪B v, w⟫ = ⟪T, P w⟫ for all w,  ‖T‖² + (c₁‖v‖)² + (c₂ m(v))² ≤ U·2‖a‖².
`factor_join_v` joins them for a general row vector (y₁, y₂) with the constant max(U_e, U_o), as `factor_join` does
without v: T passes through its Riesz representer in H (even resp. odd, since B commutes with J and v has the parity),
v := v_e + v_o, whose norms split by the parity orthogonality. `lowClause_of_rep` turns the joined bound into the
X, Y, S clause of `Freq.lowCore` (n' = 0, X = id, Y = 0, S = 0, e = U).
-/

noncomputable section
namespace Karman.Wake
namespace VK
namespace Parity

variable {H St : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup St] [InnerProductSpace ℂ St] [CompleteSpace St]

omit [CompleteSpace H] [CompleteSpace St] in
/-- An involutive isometry is self-adjoint: ⟪J x, y⟫ = ⟪x, J y⟫. -/
private lemma inner_J (J : H ≃ₗᵢ[ℂ] H) (hJ : ∀ x, J (J x) = x) (x y : H) :
    inner ℂ (J x) y = inner ℂ x (J y) := by
  conv_lhs => rw [← hJ y]
  exact J.inner_map_map x (J y)

/-- **The parity join of two factorisations with stream parts.** -/
theorem factor_join_v (J : H ≃ₗᵢ[ℂ] H) (hJ : ∀ x, J (J x) = x) (P : H →ₗᵢ[ℂ] St)
    (B : H →L[ℂ] H) (hB : ∀ x, J (B x) = B (J x)) (m : H → ℝ)
    (hm : ∀ w, m w ^ 2 = m (pe J w) ^ 2 + m (po J w) ^ 2) (c₁ c₂ : ℝ) {n : ℕ}
    (Λ₀ : H →L[ℂ] EuclideanSpace ℂ (Fin n)) (Ue Uo : ℝ)
    (he : ∀ a : EuclideanSpace ℂ (Fin n), ∃ (v : H) (T : St), J v = v ∧
      (∀ w, inner ℂ a (Λ₀ w) + inner ℂ a (Λ₀ (J w)) - inner ℂ (B v) w = inner ℂ T (P w)) ∧
      ‖T‖ ^ 2 + (c₁ * ‖v‖) ^ 2 + (c₂ * m v) ^ 2 ≤ Ue * (2 * ‖a‖ ^ 2))
    (ho : ∀ b : EuclideanSpace ℂ (Fin n), ∃ (v : H) (T : St), J v = -v ∧
      (∀ w, inner ℂ b (Λ₀ w) - inner ℂ b (Λ₀ (J w)) - inner ℂ (B v) w = inner ℂ T (P w)) ∧
      ‖T‖ ^ 2 + (c₁ * ‖v‖) ^ 2 + (c₂ * m v) ^ 2 ≤ Uo * (2 * ‖b‖ ^ 2))
    (y₁ y₂ : EuclideanSpace ℂ (Fin n)) :
    ∃ (v : H) (T : St),
      (∀ w, inner ℂ y₁ (Λ₀ w) + inner ℂ y₂ (Λ₀ (J w)) - inner ℂ (B v) w = inner ℂ T (P w)) ∧
      ‖T‖ ^ 2 + (c₁ * ‖v‖) ^ 2 + (c₂ * m v) ^ 2 ≤ max Ue Uo * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by
  set a : EuclideanSpace ℂ (Fin n) := (2⁻¹ : ℂ) • (y₁ + y₂) with ha
  set b : EuclideanSpace ℂ (Fin n) := (2⁻¹ : ℂ) • (y₁ - y₂) with hb
  obtain ⟨ve, Te, hve, hTe, hTeN⟩ := he a
  obtain ⟨vo, To, hvo, hTo, hToN⟩ := ho b
  set A := ContinuousLinearMap.adjoint P.toContinuousLinearMap with hA
  have hAi : ∀ (T : St) (w : H), inner ℂ (A T) w = inner ℂ T (P w) := fun T w => by
    rw [hA, ContinuousLinearMap.adjoint_inner_left]; rfl
  have hAn : ∀ T : St, ‖A T‖ ≤ ‖T‖ := fun T => by
    have h1 : ‖A‖ ≤ 1 := by
      rw [hA, LinearIsometryEquiv.norm_map]
      exact P.norm_toContinuousLinearMap_le
    calc ‖A T‖ ≤ ‖A‖ * ‖T‖ := A.le_opNorm T
      _ ≤ 1 * ‖T‖ := by gcongr
      _ = ‖T‖ := one_mul _
  -- ⟪B v, J w⟫ = ±⟪B v, w⟫ for v of parity ±
  have hBe : ∀ w, inner ℂ (B ve) (J w) = inner ℂ (B ve) w := fun w => by
    rw [← inner_J J hJ, hB, hve]
  have hBo : ∀ w, inner ℂ (B vo) (J w) = -inner ℂ (B vo) w := fun w => by
    rw [← inner_J J hJ, hB, hvo, map_neg, inner_neg_left]
  set re := A Te with hre
  set ro := A To with hro
  have hJe : J re = re := by
    refine ext_inner_right ℂ fun w => ?_
    rw [inner_J J hJ, hAi, hAi, ← hTe, ← hTe, hJ, hBe]
    ring
  have hJo : J ro = -ro := by
    refine ext_inner_right ℂ fun w => ?_
    rw [inner_J J hJ, inner_neg_left, hAi, hAi, ← hTo, ← hTo, hJ, hBo]
    ring
  have horth : inner ℂ re ro = (0 : ℂ) := by
    have h1 : inner ℂ re ro = inner ℂ (J re) (J ro) := (J.inner_map_map re ro).symm
    rw [hJe, hJo, inner_neg_right] at h1
    have h2 : (2 : ℂ) * inner ℂ re ro = 0 := by linear_combination h1
    simpa using h2
  have hvorth : inner ℂ ve vo = (0 : ℂ) := by
    have h1 : inner ℂ ve vo = inner ℂ (J ve) (J vo) := (J.inner_map_map ve vo).symm
    rw [hve, hvo, inner_neg_right] at h1
    have h2 : (2 : ℂ) * inner ℂ ve vo = 0 := by linear_combination h1
    simpa using h2
  refine ⟨ve + vo, P (re + ro), fun w => ?_, ?_⟩
  · rw [P.inner_map_map, inner_add_left, hAi, hAi, ← hTe, ← hTo, map_add, inner_add_left]
    have hy₁ : y₁ = a + b := by
      rw [ha, hb, ← smul_add]
      rw [show y₁ + y₂ + (y₁ - y₂) = (2 : ℂ) • y₁ by module, smul_smul]
      norm_num
    have hy₂ : y₂ = a - b := by
      rw [ha, hb, ← smul_sub]
      rw [show y₁ + y₂ - (y₁ - y₂) = (2 : ℂ) • y₂ by module, smul_smul]
      norm_num
    rw [hy₁, hy₂, inner_add_left, inner_sub_left]
    ring
  · have hp : ‖re + ro‖ ^ 2 = ‖re‖ ^ 2 + ‖ro‖ ^ 2 := by
      rw [pow_two, pow_two, pow_two]; exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero re ro horth
    have hpv : ‖ve + vo‖ ^ 2 = ‖ve‖ ^ 2 + ‖vo‖ ^ 2 := by
      rw [pow_two, pow_two, pow_two]; exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ve vo hvorth
    have hmv : m (ve + vo) ^ 2 = m ve ^ 2 + m vo ^ 2 := by
      rw [hm, pe_even_add_odd hve hvo, po_even_add_odd hve hvo]
    rw [P.norm_map, hp]
    have h1 : ‖re‖ ^ 2 ≤ ‖Te‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hAn Te) 2
    have h2 : ‖ro‖ ^ 2 ≤ ‖To‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hAn To) 2
    have hpar : 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
      have hp := parallelogram_law_with_norm ℂ y₁ y₂
      have hna : ‖a‖ = 2⁻¹ * ‖y₁ + y₂‖ := by
        rw [ha, norm_smul, norm_inv, Complex.norm_ofNat]
      have hnb : ‖b‖ = 2⁻¹ * ‖y₁ - y₂‖ := by
        rw [hb, norm_smul, norm_inv, Complex.norm_ofNat]
      rw [hna, hnb]
      nlinarith [hp]
    have hA0 : 0 ≤ 2 * ‖a‖ ^ 2 := by positivity
    have hB0 : 0 ≤ 2 * ‖b‖ ^ 2 := by positivity
    have e1 : Ue * (2 * ‖a‖ ^ 2) ≤ max Ue Uo * (2 * ‖a‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hA0
    have e2 : Uo * (2 * ‖b‖ ^ 2) ≤ max Ue Uo * (2 * ‖b‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hB0
    have hsplit : ‖re‖ ^ 2 + ‖ro‖ ^ 2 + (c₁ * ‖ve + vo‖) ^ 2 + (c₂ * m (ve + vo)) ^ 2 ≤
        (‖Te‖ ^ 2 + (c₁ * ‖ve‖) ^ 2 + (c₂ * m ve) ^ 2) + (‖To‖ ^ 2 + (c₁ * ‖vo‖) ^ 2 + (c₂ * m vo) ^ 2) := by
      rw [mul_pow, mul_pow, hpv, hmv, mul_pow, mul_pow, mul_pow, mul_pow, mul_add, mul_add]
      linarith [h1, h2]
    calc ‖re‖ ^ 2 + ‖ro‖ ^ 2 + (c₁ * ‖ve + vo‖) ^ 2 + (c₂ * m (ve + vo)) ^ 2
        ≤ Ue * (2 * ‖a‖ ^ 2) + Uo * (2 * ‖b‖ ^ 2) := by linarith
      _ ≤ max Ue Uo * (2 * ‖a‖ ^ 2) + max Ue Uo * (2 * ‖b‖ ^ 2) := by linarith
      _ = max Ue Uo * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by rw [← hpar]; ring

/-- **The representation bound with stream part for joined rows** Λ w = append(Λ₀ w, Λ₀ (J w)). -/
theorem rep_joined_v (J : H ≃ₗᵢ[ℂ] H) (hJ : ∀ x, J (J x) = x) (P : H →ₗᵢ[ℂ] St)
    (B : H →L[ℂ] H) (hB : ∀ x, J (B x) = B (J x)) (m : H → ℝ)
    (hm : ∀ w, m w ^ 2 = m (pe J w) ^ 2 + m (po J w) ^ 2) (c₁ c₂ : ℝ) {n : ℕ}
    (Λ₀ : H →L[ℂ] EuclideanSpace ℂ (Fin n)) (Ue Uo : ℝ)
    (he : ∀ a : EuclideanSpace ℂ (Fin n), ∃ (v : H) (T : St), J v = v ∧
      (∀ w, inner ℂ a (Λ₀ w) + inner ℂ a (Λ₀ (J w)) - inner ℂ (B v) w = inner ℂ T (P w)) ∧
      ‖T‖ ^ 2 + (c₁ * ‖v‖) ^ 2 + (c₂ * m v) ^ 2 ≤ Ue * (2 * ‖a‖ ^ 2))
    (ho : ∀ b : EuclideanSpace ℂ (Fin n), ∃ (v : H) (T : St), J v = -v ∧
      (∀ w, inner ℂ b (Λ₀ w) - inner ℂ b (Λ₀ (J w)) - inner ℂ (B v) w = inner ℂ T (P w)) ∧
      ‖T‖ ^ 2 + (c₁ * ‖v‖) ^ 2 + (c₂ * m v) ^ 2 ≤ Uo * (2 * ‖b‖ ^ 2))
    (x : EuclideanSpace ℂ (Fin (n + n))) :
    ∃ (v : H) (T : St), (∀ w, inner ℂ x (appendL n n (Λ₀ w, Λ₀ (J w))) - inner ℂ (B v) w = inner ℂ T (P w)) ∧
      ‖T‖ ^ 2 + (c₁ * ‖v‖) ^ 2 + (c₂ * m v) ^ 2 ≤ max Ue Uo * ‖x‖ ^ 2 := by
  obtain ⟨v, T, hT, hN⟩ := factor_join_v J hJ P B hB m hm c₁ c₂ Λ₀ Ue Uo he ho (splitL n n x).1 (splitL n n x).2
  refine ⟨v, T, fun w => ?_, ?_⟩
  · rw [inner_appendL_right]; exact hT w
  · rw [norm_sq_splitL]; exact hN

omit [CompleteSpace H] [CompleteSpace St] in
/-- **The X, Y, S clause with stream part from a representation bound** (n' = 0, X = id, Y = 0, S = 0, e = U):
the shape of the factorisation clause of `Freq.lowCore` (LowWire.lean). -/
theorem lowClause_of_rep {n : ℕ} (Λ : H →L[ℂ] EuclideanSpace ℂ (Fin n)) (B : H →L[ℂ] H) (P : H →L[ℂ] St)
    (m : H → ℝ) (c₁ c₂ U : ℝ)
    (h : ∀ x : EuclideanSpace ℂ (Fin n), ∃ (v : H) (T : St),
      (∀ w, inner ℂ x (Λ w) - inner ℂ (B v) w = inner ℂ T (P w)) ∧
      ‖T‖ ^ 2 + (c₁ * ‖v‖) ^ 2 + (c₂ * m v) ^ 2 ≤ U * ‖x‖ ^ 2) :
    ∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
       (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → H)
       (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
      (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
      (∀ x y, ‖T x y‖^2 + (c₁ * ‖v x y‖)^2 + (c₂ * m (v x y))^2 ≤
        ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
      (∀ x, 0 ≤ (inner ℂ x (((U - e : ℝ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re) := by
  choose v T hT hN using h
  refine ⟨0, LinearEquiv.refl ℂ _, 0, 0, U, fun x _ => v x, fun x _ => T x, fun x y w => hT x w,
    fun x y => ?_, fun x => ?_⟩
  · have hy : y = 0 := Subsingleton.elim _ _
    subst hy
    simp only [map_zero, LinearMap.zero_apply, add_zero, norm_zero, ContinuousLinearMap.zero_apply,
      inner_zero_right, Complex.zero_re]
    norm_num
    exact hN x
  · simp

end Parity
end VK
end Karman.Wake

#print axioms Karman.Wake.VK.Parity.factor_join_v
#print axioms Karman.Wake.VK.Parity.rep_joined_v
#print axioms Karman.Wake.VK.Parity.lowClause_of_rep
