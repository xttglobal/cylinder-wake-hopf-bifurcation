import Karman.FactorJoinV

/-! # The k = 1 factorisation clause with the deflation vector

`notes/lean/factorisation-spec.md` §6 (k = 1 'e'). The k = 1 separation record (sep-1e.txt, `separation.py:upper` with
q = 1) certifies, for one vector a (the deflation vector of `finish`: U + G − aa* ⪯ top·I) and every row vector x,
a stream field v and a stress T with
  ⟪x, Λ w⟫ − ⟪B v, w⟫ = ⟪T, P w⟫ for all w,   ‖T‖² + (c₁‖v‖)² + (c₂ m(v))² ≤ U‖x‖² + |⟪a, x⟫|².
`centreClause_of_rep` turns this into the X, Y, S clause of `BandSector.centreCoreS` with the side condition f x = 0,
f = ⟪a, ·⟫: n' = 0, X = id, Y = 0, S = a⟪a, ·⟫ (so Re⟪x, S x⟫ = |⟪a, x⟫|²), e = U, and on ker f the form
(U − e)·I − S is 0.
-/

noncomputable section
namespace Karman.Wake
namespace VK
namespace Parity

variable {H St : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup St] [InnerProductSpace ℂ St]

/-- The rank-one operator x ↦ ⟪a, x⟫ a on ℂⁿ. -/
def rankOne {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (innerSL ℂ a).smulRight a

lemma rankOne_apply {n : ℕ} (a x : EuclideanSpace ℂ (Fin n)) : rankOne a x = inner ℂ a x • a := rfl

lemma re_inner_rankOne {n : ℕ} (a x : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ x (rankOne a x)).re = ‖inner ℂ a x‖ ^ 2 := by
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm x a, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- **The X, Y, S clause with the deflation vector from a representation bound** (the shape of the factorisation
clause of `centreCoreS`, f = ⟪a, ·⟫). -/
theorem centreClause_of_rep {n : ℕ} (Λ : H →L[ℂ] EuclideanSpace ℂ (Fin n)) (B : H →L[ℂ] H) (P : H →L[ℂ] St)
    (m : H → ℝ) (c₁ c₂ U : ℝ) (a : EuclideanSpace ℂ (Fin n))
    (h : ∀ x : EuclideanSpace ℂ (Fin n), ∃ (v : H) (T : St),
      (∀ w, inner ℂ x (Λ w) - inner ℂ (B v) w = inner ℂ T (P w)) ∧
      ‖T‖ ^ 2 + (c₁ * ‖v‖) ^ 2 + (c₂ * m v) ^ 2 ≤ U * ‖x‖ ^ 2 + ‖inner ℂ a x‖ ^ 2) :
    ∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
       (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → H)
       (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
      (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
      (∀ x y, ‖T x y‖^2 + (c₁ * ‖v x y‖)^2 + (c₂ * m (v x y))^2 ≤
        ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
      (∀ x, innerSL ℂ a x = 0 → 0 ≤ (inner ℂ x (((U - e : ℝ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re) := by
  choose v T hT hN using h
  refine ⟨0, LinearEquiv.refl ℂ _, 0, rankOne a, U, fun x _ => v x, fun x _ => T x, fun x y w => hT x w,
    fun x y => ?_, fun x hx => ?_⟩
  · have hy : y = 0 := Subsingleton.elim _ _
    subst hy
    rw [re_inner_rankOne]
    simp only [map_zero, LinearMap.zero_apply, add_zero, norm_zero]
    norm_num
    linarith [hN x]
  · have hx' : inner ℂ a x = 0 := hx
    simp [rankOne_apply, hx']

end Parity
end VK
end Karman.Wake

#print axioms Karman.Wake.VK.Parity.centreClause_of_rep
