import Karman.WideFeatures
import Karman.WideBins
import Karman.JetExpand
import Karman.JetPairProj

/-! # Grouped direct comparison on the unit bidisc

In jetcheck.py:204–210, 217–225 and 267–278, the linear entry is
removed from the grouped direct table. All its errors are retained.
The sharp rectangular estimates use a different order of summation.
-/

namespace Karman.Wake
open JetData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem wide_grid (R V : ℕ → ℕ → E)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (em : E →ₗᵢ[ℂ] F) (rT r₀ v₀ : ℕ → ℕ → F)
    (hStress : ∀ k ≤ 1, ∀ i ∈ Finset.range 13,
      (∀ u, inner ℂ u (R k i) = inner ℂ (em u) (rT k i)) ∧
      ‖r₀ k i‖ ≤ 1.00000001 * rr k i ∧ ‖rT k i - r₀ k i‖ ≤ 1.00000001 * dr k i)
    (hTrial : ∀ k ≤ 1, ∀ i ∈ Finset.range 6,
      ‖v₀ k i‖ ≤ 1.00000001 * vv k i ∧ ‖em (V k i) - v₀ k i‖ ≤ 1.00000001 * dv k i)
    (hGrid : ∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖(if k = 0 then inner ℂ (v₀ (1-k) j) (r₀ k i) else inner ℂ (r₀ k i) (v₀ (1-k) j)) -
        pairing k i j‖ ≤ 0.00000001 * rr k i * vv (1-k) j + 1 / 10 ^ 140) :
    (∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖inner ℂ (V 1 j) (R 0 i) - pairing 0 i j‖ ≤ wideFee i j * 1.00000001) ∧
    (∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖(if k = 0 then inner ℂ (v₀ (1-k) j) (r₀ k i) else inner ℂ (r₀ k i) (v₀ (1-k) j)) -
        pairing k i j‖ ≤ 0.00000001 * rr k i * vv (1-k) j + 1 / 10 ^ 135) := by
  constructor
  · intro i hi j hj
    obtain ⟨h,hr,hd⟩ := hStress 0 (by decide) i hi
    obtain ⟨hv,he⟩ := hTrial 1 le_rfl j hj
    rw [h]
    exact wide_features _ _ _ _ i j hr hv hd he (hGrid 0 (by decide) i hi j hj)
  · intro k hk i hi j hj
    exact (hGrid k hk i hi j hj).trans (add_le_add le_rfl
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by decide : 135 ≤ 140))))

theorem wide_scalar [CompleteSpace E] (L : E →L[ℂ] E) (R V : ℕ → ℕ → E)
    (s t : ℂ) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (U Z : E) (hU : U = ∑ j ∈ Finset.range 6, monoC s t j • V 0 j)
    (hZ : Z = ∑ j ∈ Finset.range 6, monoC (star s) (star t) j • V 1 j)
    (hg : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖inner ℂ (V 1 j) (R 0 i) - pairing 0 i j‖ ≤ wideFee i j * 1.00000001)
    (ho : checkOther wideFee < 0.00000037) (e p : ℝ) (hp : e * 1.00000001 < p)
    (he : ‖inner ℂ Z (L U - ∑ i ∈ Finset.range 13, monoC s t i • R 0 i)‖ ≤ e) :
    ‖inner ℂ Z (L U) - directLead*t‖ ≤ 0.00000037 + p := by
  have h := wide_bins s t hs ht (fun i j => inner ℂ (V 1 j) (R 0 i)) wideFee hg ho
  rw [add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ h)
  subst U Z
  have hx := jet_expand L s t V R 0 (by decide)
  simp only [if_true, Nat.sub_zero] at hx
  rw [hx]
  exact he.trans ((le_mul_of_one_le_right ((norm_nonneg _).trans he) (by norm_num)).trans hp.le)

#print axioms wide_grid
#print axioms wide_scalar
end Karman.Wake
