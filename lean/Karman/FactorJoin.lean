import Karman.ParitySplit

/-! # Joining the two parity factorisations of the separation records

`notes/lean/factorisation-spec.md` §4 item 6 and §7 item 4. The separation program certifies the factorisation of
the row functional separately for the even and the odd parity, each on the upper half mesh. In Lean the rows are
Λ w = (Λ₀ w, Λ₀ (J w)) (`LowCells.lam1`: the rows of w and of its reflection). The even certificate represents the
functional w ↦ ⟪a, Λ₀ w⟫ + ⟪a, Λ₀ (J w)⟫ (row vector (a, a)), the odd one w ↦ ⟪b, Λ₀ w⟫ − ⟪b, Λ₀ (J w)⟫ (row
vector (b, −b)), each by some T in the stress space with ‖T‖² ≤ U·‖(a, ±a)‖². This module joins them for a general row
vector (y₁, y₂) with the constant max(U_e, U_o).

The representers are replaced by their Riesz representers in H (r = P† T, ‖r‖ ≤ ‖T‖), which are even resp. odd
under J, hence orthogonal; T := P(r_e + r_o) then has ‖T‖² = ‖r_e‖² + ‖r_o‖².

Designs compared: (i) rejected, add the two stress fields T_e + T_o directly (their cross term is not controlled:
a factor 2 is lost); (ii) adopted, pass through H, where the parity orthogonality is the involution J alone.
-/

noncomputable section
namespace Karman.Wake
namespace VK
namespace Parity

variable {H St : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup St] [InnerProductSpace ℂ St] [CompleteSpace St]

/-- **The parity join of two factorisations.** -/
theorem factor_join (J : H ≃ₗᵢ[ℂ] H) (hJ : ∀ x, J (J x) = x) (P : H →ₗᵢ[ℂ] St) {n : ℕ}
    (Λ₀ : H →L[ℂ] EuclideanSpace ℂ (Fin n)) (Ue Uo : ℝ)
    (he : ∀ a : EuclideanSpace ℂ (Fin n), ∃ T : St,
      (∀ w, inner ℂ a (Λ₀ w) + inner ℂ a (Λ₀ (J w)) = inner ℂ T (P w)) ∧ ‖T‖ ^ 2 ≤ Ue * (2 * ‖a‖ ^ 2))
    (ho : ∀ b : EuclideanSpace ℂ (Fin n), ∃ T : St,
      (∀ w, inner ℂ b (Λ₀ w) - inner ℂ b (Λ₀ (J w)) = inner ℂ T (P w)) ∧ ‖T‖ ^ 2 ≤ Uo * (2 * ‖b‖ ^ 2))
    (y₁ y₂ : EuclideanSpace ℂ (Fin n)) :
    ∃ T : St, (∀ w, inner ℂ y₁ (Λ₀ w) + inner ℂ y₂ (Λ₀ (J w)) = inner ℂ T (P w)) ∧
      ‖T‖ ^ 2 ≤ max Ue Uo * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by
  set a : EuclideanSpace ℂ (Fin n) := (2⁻¹ : ℂ) • (y₁ + y₂) with ha
  set b : EuclideanSpace ℂ (Fin n) := (2⁻¹ : ℂ) • (y₁ - y₂) with hb
  obtain ⟨Te, hTe, hTeN⟩ := he a
  obtain ⟨To, hTo, hToN⟩ := ho b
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
  set re := A Te with hre
  set ro := A To with hro
  -- parity of the representers
  have hJe : J re = re := by
    refine ext_inner_right ℂ fun w => ?_
    rw [inner_J_left hJ, hAi, hAi, ← hTe, ← hTe, hJ]
    ring
  have hJo : J ro = -ro := by
    refine ext_inner_right ℂ fun w => ?_
    rw [inner_J_left hJ, inner_neg_left, hAi, hAi, ← hTo, ← hTo, hJ]
    ring
  have horth : inner ℂ re ro = (0 : ℂ) := by
    have h1 : inner ℂ re ro = inner ℂ (J re) (J ro) := (J.inner_map_map re ro).symm
    rw [hJe, hJo, inner_neg_right] at h1
    have h2 : (2 : ℂ) * inner ℂ re ro = 0 := by linear_combination h1
    simpa using h2
  refine ⟨P (re + ro), fun w => ?_, ?_⟩
  · rw [P.inner_map_map, inner_add_left, hAi, hAi, ← hTe, ← hTo]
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
    calc ‖re‖ ^ 2 + ‖ro‖ ^ 2 ≤ Ue * (2 * ‖a‖ ^ 2) + Uo * (2 * ‖b‖ ^ 2) := by linarith
      _ ≤ max Ue Uo * (2 * ‖a‖ ^ 2) + max Ue Uo * (2 * ‖b‖ ^ 2) := by linarith
      _ = max Ue Uo * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by rw [← hpar]; ring

end Parity
end VK
end Karman.Wake

#print axioms Karman.Wake.VK.Parity.factor_join
