import Karman.JetPoly
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Expansion of the direct and adjoint jet pairings -/

namespace Karman.Wake

open JetData

/-- Conjugate linearity in the first slot leaves the same monomial factors
in the two expansions, with the residual paired on the selected side. -/
theorem jet_expand {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (s t : ℂ) (V R : ℕ → ℕ → E) (k : ℕ) (hk : k ≤ 1) :
    let U := ∑ j ∈ Finset.range 6, monoC s t j • V 0 j
    let Z := ∑ j ∈ Finset.range 6, monoC (star s) (star t) j • V 1 j
    let r := L U - ∑ i ∈ Finset.range 13, monoC s t i • R 0 i
    let q := ContinuousLinearMap.adjoint L Z -
      ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • R 1 i
    inner ℂ Z (L U) - (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
      (if k = 0 then inner ℂ (V (1 - k) j) (R k i) else inner ℂ (R k i) (V (1 - k) j)) *
        monoC s t i * monoC s t j) =
      if k = 0 then inner ℂ Z r else inner ℂ q U := by
  have hconj (i : ℕ) : star (monoC (star s) (star t) i) = monoC s t i := by
    simp only [monoC, star_mul', star_pow, star_star]
  dsimp only
  rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
  · simp only [ite_true, Nat.sub_zero]
    rw [inner_sub_right]
    congr 1
    rw [inner_sum]
    simp_rw [sum_inner]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, hconj,
      mul_assoc, mul_comm, mul_left_comm]
  · simp only [if_neg (by decide : (1 : ℕ) ≠ 0), Nat.sub_self]
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
    congr 1
    rw [sum_inner]
    simp_rw [inner_sum]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, hconj,
      mul_assoc, mul_comm]

#print axioms jet_expand

end Karman.Wake
