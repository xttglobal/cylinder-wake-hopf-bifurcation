import Karman.JetPoly
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic

/-! # Variation of the derivative of one pairing monomial -/

noncomputable section
namespace Karman.Wake

def pairVar (S T d : ℝ) (n k : ℕ) : ℝ :=
  if k = 1 then n * d * S ^ (n - 1) else S ^ n * k * T ^ (k - 1)

private theorem pair_pow_sub {s s₀ : ℂ} {S d : ℝ} (hs : ‖s‖ ≤ S) (h₀ : ‖s₀‖ ≤ S)
    (hd : ‖s - s₀‖ ≤ d) (n : ℕ) :
    ‖s ^ n - s₀ ^ n‖ ≤ n * d * S ^ (n - 1) := by
  have hS := (norm_nonneg _).trans hs
  rw [← geom_sum₂_mul, Complex.norm_mul, mul_right_comm (n : ℝ) d]
  refine mul_le_mul ?_ hd (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∑ _i ∈ Finset.range n, S ^ (n - 1) := by
      apply norm_sum_le_of_le
      intro i hi
      rw [Complex.norm_mul, Complex.norm_pow, Complex.norm_pow]
      have hi' := Finset.mem_range.mp hi
      calc
        _ ≤ S ^ i * S ^ (n - 1 - i) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs _)
            (pow_le_pow_left₀ (norm_nonneg _) h₀ _) (by positivity) (by positivity)
        _ = _ := by rw [← pow_add, show i + (n - 1 - i) = n - 1 by omega]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Compare the derivative in the second variable with its value at `(s₀, 0)`. -/
theorem pair_mono (s s₀ t p : ℂ) (S T d : ℝ) (n k : ℕ)
    (hs : ‖s‖ ≤ S) (h₀ : ‖s₀‖ ≤ S) (ht : ‖t‖ ≤ T) (hd : ‖s - s₀‖ ≤ d) :
    ∃ w : ℂ, HasDerivAt (fun z : ℂ => p * s ^ n * z ^ k) w t ∧
      ‖w - (if k = 1 then p * s₀ ^ n else 0)‖ ≤ JetData.modulus p * pairVar S T d n k := by
  refine ⟨_, (hasDerivAt_pow k t).const_mul (p * s ^ n), ?_⟩
  have hp : ‖p‖ ≤ JetData.modulus p := by
    unfold JetData.modulus
    rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 10) _), mul_comm]
    exact (Int.lt_floor_add_one _).le
  have hp₀ := (norm_nonneg _).trans hp
  by_cases hk : k = 1
  · subst k
    simp only [pairVar, if_true, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one,
      ← mul_sub, Complex.norm_mul]
    exact mul_le_mul hp (pair_pow_sub hs h₀ hd n) (norm_nonneg _) hp₀
  have hS := (norm_nonneg _).trans hs
  simp only [pairVar, if_neg hk, sub_zero, Complex.norm_mul, Complex.norm_pow,
    Complex.norm_natCast]
  rw [mul_assoc ‖p‖, ← mul_assoc (‖s‖ ^ n)]
  gcongr

#print axioms pair_mono

end Karman.Wake
