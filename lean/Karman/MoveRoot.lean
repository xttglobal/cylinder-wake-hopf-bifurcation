import Karman.Statement
import Karman.Localization
import Karman.JetPoly

/-!
# The trial combination at the Lean root is dominated by the sum of its order fields

`move_pair` evaluates the trials at U = A.U t = Σ_{j<6} s^a t^b V₀ⱼ (s = (l − LC)/H0, t = `selected A.scalar`,
`pencilAt_band_shape`). The program's joint weights (`jet.py:weights` with `joint`, every order coefficient 1)
are built from Σ_j (cell bound of V₀ⱼ), not from the stored root. On J, ‖s‖ ≤ 1/8 and ‖t‖ < .068, so every
monomial has modulus ≤ 1, and any seminorm of U (a cell sup, a cell L² mass) is at most the sum of the
seminorms of the order fields. No bridge between the stored root and the Lean root is needed for these weights.
-/

noncomputable section
namespace Karman.Wake
open JetData

theorem scaled_norm_le {l : ℝ} (hl : l ∈ J) : ‖((l : ℂ) - LC) / H0‖ ≤ 1 / 8 := by
  have hH : (0 : ℝ) < H0 := by rw [H0, Rat.cast_pos]; decide +kernel
  have he : ((l : ℂ) - LC) / H0 = (((l - LC) / H0 : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hH, div_le_iff₀ hH, abs_le]
  obtain ⟨h1, h2⟩ := hl
  simp only [LC, H0] at *
  push_cast at *
  constructor <;> linarith

theorem norm_monoC_le_one {s t : ℂ} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) (i : ℕ) : ‖monoC s t i‖ ≤ 1 := by
  rw [monoC, norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hs) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) ht)

/-- Any seminorm of a trial combination with monomials of modulus ≤ 1 is at most the sum of the seminorms of
the order fields. -/
theorem seminorm_trial_le {E : Type*} [AddCommGroup E] [Module ℂ E] (p : Seminorm ℂ E) {s t : ℂ}
    (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) (V : ℕ → E) (n : ℕ) :
    p (∑ j ∈ Finset.range n, monoC s t j • V j) ≤ ∑ j ∈ Finset.range n, p (V j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine (map_add_le_add p _ _).trans (add_le_add ih ?_)
    rw [map_smul_eq_mul]
    exact mul_le_of_le_one_left (apply_nonneg p _) (norm_monoC_le_one hs ht n)

/-- The form used for `move_pair` on J: s = (l − LC)/H0 (or its conjugate), ‖t‖ < .068. -/
theorem seminorm_trial_root_le {E : Type*} [AddCommGroup E] [Module ℂ E] (p : Seminorm ℂ E) {l : ℝ}
    (hl : l ∈ J) {t : ℂ} (ht : ‖t‖ < 0.068) (V : ℕ → E) :
    p (∑ j ∈ Finset.range 6, monoC (((l : ℂ) - LC) / H0) t j • V j) ≤ ∑ j ∈ Finset.range 6, p (V j) ∧
    p (∑ j ∈ Finset.range 6, monoC (star (((l : ℂ) - LC) / H0)) t j • V j) ≤
      ∑ j ∈ Finset.range 6, p (V j) := by
  have hs := (scaled_norm_le hl).trans (by norm_num : (1 / 8 : ℝ) ≤ 1)
  have ht1 : ‖t‖ ≤ 1 := ht.le.trans (by norm_num)
  exact ⟨seminorm_trial_le p hs ht1 V 6, seminorm_trial_le p ((norm_star _).le.trans hs) ht1 V 6⟩

#print axioms seminorm_trial_root_le

end Karman.Wake
