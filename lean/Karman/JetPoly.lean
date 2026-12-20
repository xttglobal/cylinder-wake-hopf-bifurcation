import Karman.JetData

/-! # Polynomial remainder after removing the two linear jet terms -/

noncomputable section
namespace Karman.Wake.JetData

def monoC (s t : ℂ) (i : ℕ) : ℂ := s ^ (degree i).1 * t ^ (degree i).2

def allowance (k i j : ℕ) : ℝ :=
  (rr k i * dv (1 - k) j + dr k i * (vv (1 - k) j + dv (1 - k) j) +
    0.00000001 * rr k i * vv (1 - k) j) * up + 1 / 10 ^ 135

private theorem mul_bound {x y : ℂ} {X Y : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) :
    ‖x * y‖ ≤ X * Y := by
  rw [Complex.norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem norm_monoC_le {s t : ℂ} {S D : ℝ} (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ D) (i : ℕ) :
    ‖monoC s t i‖ ≤ mon S D i := by
  unfold monoC mon
  apply mul_bound
  · rw [Complex.norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hs _
  · rw [Complex.norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ht _

private theorem coeff_bound (p : Prop) [Decidable p] {x y : ℂ} {e : ℝ}
    (h : ‖x - y‖ ≤ e) :
    ‖x - (if p then y else 0)‖ ≤ (if p then 0 else modulus y) + e := by
  by_cases hp : p
  · rwa [if_pos hp, if_pos hp, zero_add]
  rw [if_neg hp, if_neg hp, sub_zero, add_comm]
  have hy : ‖y‖ ≤ modulus y := by
    unfold modulus
    rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 10) _), mul_comm]
    exact (Int.lt_floor_add_one _).le
  have hx := norm_add_le (x - y) y
  rw [sub_add_cancel] at hx
  exact hx.trans (add_le_add h hy)

private theorem central_sum (f : ℕ → ℕ → ℂ) :
    (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
      if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then f i j else 0) = f 0 2 + f 2 0 := by
  have split_term (i j : ℕ) :
      (if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then f i j else 0) =
      (if j = 2 then (if i = 0 then f i j else 0) else 0) +
      (if j = 0 then (if i = 2 then f i j else 0) else 0) := by
    by_cases hi : i = 0
    · subst i
      simp
    by_cases hi' : i = 2
    · subst i
      simp
    simp [hi, hi']
  simp only [split_term, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (by decide : 2 ∈ Finset.range 6), if_pos (by decide : 0 ∈ Finset.range 6),
    if_pos (by decide : 2 ∈ Finset.range 13), if_pos (by decide : 0 ∈ Finset.range 13)]

/-- The two linear coefficients contribute only their errors to the remainder. -/
theorem jet_poly {s t : ℂ} {S D : ℝ} (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ D) (k : ℕ)
    (a : ℕ → ℕ → ℂ)
    (he : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖a i j - pairing k i j‖ ≤ allowance k i j) :
    ‖(∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6, a i j * monoC s t i * monoC s t j) -
      (pairing k 0 2 + pairing k 2 0) * t‖ ≤ poly S D k := by
  have lead :
      (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
        (if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then pairing k i j else 0) *
          monoC s t i * monoC s t j) = (pairing k 0 2 + pairing k 2 0) * t := by
    simp only [ite_mul, zero_mul]
    rw [central_sum (fun i j => pairing k i j * monoC s t i * monoC s t j)]
    simp [monoC, degree, add_mul]
  rw [← lead, poly]
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  apply norm_sum_le_of_le
  intro i hi
  apply norm_sum_le_of_le
  intro j hj
  exact mul_bound (mul_bound (coeff_bound _ (he i hi j hj)) (norm_monoC_le hs ht i))
    (norm_monoC_le hs ht j)

#print axioms norm_monoC_le
#print axioms jet_poly

end Karman.Wake.JetData
