import Karman.FactorJoin
import Karman.ParityJoin

/-! # The factorisation clause of the cores from a representation bound

`notes/lean/factorisation-spec.md` §§1, 6. The consumers of the factorisation clause (`joint_elim`, `high_joint`)
use it only through: for every row vector x there is a stress T with ⟪x, Λ w⟫ = ⟪T, P w⟫ for all w and
‖T‖² ≤ U‖x‖². The separation records certify exactly that (∀ x ∃ y). This module turns such a representation
bound into the X, Y, S form in which `rotCore` (RotWire.lean) states the clause, with n' = 0, X = id, Y = 0,
S = 0, e = U; and splits a row vector of the joined rows (`Parity.appendL`, as `LowCells.lam1`) into its halves,
so that `Parity.factor_join` applies (the splitting is ParityJoin's `splitL`).
-/

noncomputable section
namespace Karman.Wake
namespace VK
namespace Parity

/-- ⟪x, append(p, q)⟫ = ⟪x₁, p⟫ + ⟪x₂, q⟫, with (x₁, x₂) = `splitL` x (ParityJoin.lean). -/
theorem inner_appendL_right {m n : ℕ} (x : EuclideanSpace ℂ (Fin (m + n)))
    (p : EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin n)) :
    inner ℂ x (appendL m n p) = inner ℂ (splitL m n x).1 p.1 + inner ℂ (splitL m n x).2 p.2 := by
  conv_lhs => rw [← append_split x]
  exact inner_appendL _ _

/-- ‖x‖² = ‖x₁‖² + ‖x₂‖². -/
theorem norm_sq_splitL {m n : ℕ} (x : EuclideanSpace ℂ (Fin (m + n))) :
    ‖x‖ ^ 2 = ‖(splitL m n x).1‖ ^ 2 + ‖(splitL m n x).2‖ ^ 2 := by
  conv_lhs => rw [← append_split x]
  exact norm_appendL_sq _

variable {H St : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup St] [InnerProductSpace ℂ St]

/-- **The representation bound for joined rows** Λ w = append(Λ₀ w, Λ₀ (J w)), from the two parity certificates. -/
theorem rep_joined [CompleteSpace H] [CompleteSpace St] (J : H ≃ₗᵢ[ℂ] H) (hJ : ∀ x, J (J x) = x)
    (P : H →ₗᵢ[ℂ] St) {n : ℕ} (Λ₀ : H →L[ℂ] EuclideanSpace ℂ (Fin n)) (Ue Uo : ℝ)
    (he : ∀ a : EuclideanSpace ℂ (Fin n), ∃ T : St,
      (∀ w, inner ℂ a (Λ₀ w) + inner ℂ a (Λ₀ (J w)) = inner ℂ T (P w)) ∧ ‖T‖ ^ 2 ≤ Ue * (2 * ‖a‖ ^ 2))
    (ho : ∀ b : EuclideanSpace ℂ (Fin n), ∃ T : St,
      (∀ w, inner ℂ b (Λ₀ w) - inner ℂ b (Λ₀ (J w)) = inner ℂ T (P w)) ∧ ‖T‖ ^ 2 ≤ Uo * (2 * ‖b‖ ^ 2))
    (x : EuclideanSpace ℂ (Fin (n + n))) :
    ∃ T : St, (∀ w, inner ℂ x (appendL n n (Λ₀ w, Λ₀ (J w))) = inner ℂ T (P w)) ∧
      ‖T‖ ^ 2 ≤ max Ue Uo * ‖x‖ ^ 2 := by
  obtain ⟨T, hT, hN⟩ := factor_join J hJ P Λ₀ Ue Uo he ho (splitL n n x).1 (splitL n n x).2
  refine ⟨T, fun w => ?_, ?_⟩
  · rw [inner_appendL_right]; exact hT w
  · rw [norm_sq_splitL]; exact hN

/-- **The X, Y, S clause of `rotCore` from a representation bound** (n' = 0, X = id, Y = 0, S = 0, e = U). -/
theorem rotClause_of_rep {n : ℕ} (Λ : H →L[ℂ] EuclideanSpace ℂ (Fin n)) (P : H →L[ℂ] St) (U : ℝ)
    (h : ∀ x : EuclideanSpace ℂ (Fin n), ∃ T : St,
      (∀ w, inner ℂ x (Λ w) = inner ℂ T (P w)) ∧ ‖T‖ ^ 2 ≤ U * ‖x‖ ^ 2) :
    ∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
       (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
      (∀ x y w, inner ℂ x (Λ w) = inner ℂ (T x y) (P w)) ∧
      (∀ x y, ‖T x y‖^2 ≤ ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
      (∀ x, 0 ≤ (inner ℂ x (((U - e : ℝ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re) := by
  choose T hT hN using h
  refine ⟨0, LinearEquiv.refl ℂ _, 0, 0, U, fun x _ => T x, fun x y w => hT x w, fun x y => ?_, fun x => ?_⟩
  · have hy : y = 0 := Subsingleton.elim _ _
    subst hy
    simp only [map_zero, LinearMap.zero_apply, add_zero, norm_zero, ContinuousLinearMap.zero_apply,
      inner_zero_right, Complex.zero_re, zero_add]
    norm_num
    exact hN x
  · simp

end Parity
end VK
end Karman.Wake

#print axioms Karman.Wake.VK.Parity.rep_joined
#print axioms Karman.Wake.VK.Parity.rotClause_of_rep
