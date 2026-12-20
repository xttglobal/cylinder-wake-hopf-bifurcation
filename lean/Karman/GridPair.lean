import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- A relative squared-norm estimate on all linear combinations gives a
pairing estimate with the same relative constant. -/
theorem grid_pair {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x y : E) (a b : F) (ε : ℝ)
    (h : ∀ c : ℂ, |‖x + c • y‖ ^ 2 - ‖a + c • b‖ ^ 2| ≤ ε * ‖a + c • b‖ ^ 2)
    (hy : |‖y‖ ^ 2 - ‖b‖ ^ 2| ≤ ε * ‖b‖ ^ 2) (he : 0 ≤ ε) :
    ‖inner ℂ x y - inner ℂ a b‖ ≤ ε * ‖a‖ * ‖b‖ := by
  have vanish (v : E) (hv : |‖v‖ ^ 2| ≤ 0) : v = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (abs_nonpos_iff.mp hv))
  by_cases ha : a = 0
  · have hx := vanish x (by simpa [ha] using h 0)
    simp [ha, hx]
  by_cases hb : b = 0
  · have hy' := vanish y (by simpa [hb] using hy)
    simp [hb, hy']
  let d := inner ℂ x y - inner ℂ a b
  change ‖d‖ ≤ _
  by_cases hd : d = 0
  · rw [hd, norm_zero]
    exact mul_nonneg (mul_nonneg he (norm_nonneg _)) (norm_nonneg _)
  -- Balance the reference norms and rotate the pairing error to the positive real axis.
  let r := ‖a‖ / ‖b‖
  have hr : 0 < r := div_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  have hrb : r * ‖b‖ = ‖a‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hb)
  let c : ℂ := (r : ℂ) * ((‖d‖ : ℂ) / d)
  have hc : ‖c • b‖ = ‖a‖ := by
    unfold c
    rw [norm_smul, norm_mul, norm_div, Complex.norm_of_nonneg hr.le,
      Complex.norm_of_nonneg (norm_nonneg d), div_self (norm_ne_zero_iff.mpr hd), mul_one, hrb]
  have hphase : RCLike.re (c * d) = r * ‖d‖ := by
    unfold c
    rw [mul_assoc, div_mul_cancel₀ _ hd, ← Complex.ofReal_mul, RCLike.re_eq_complex_re,
      Complex.ofReal_re]
  -- The diagonal terms cancel between the opposite tests.
  have hp := (abs_le.mp (h c)).2
  have hm := (abs_le.mp (h (-c))).1
  simp only [norm_add_sq (𝕜 := ℂ), inner_smul_right, hc] at hp
  simp only [neg_smul, ← sub_eq_add_neg, norm_sub_sq (𝕜 := ℂ), inner_smul_right, hc] at hm
  apply le_of_mul_le_mul_left _ hr
  calc
    r * ‖d‖ = RCLike.re (c * d) := hphase.symm
    _ ≤ ε * ‖a‖ ^ 2 := by
      unfold d
      rw [mul_sub, map_sub]
      linarith only [hp, hm]
    _ = ε * ‖a‖ * (r * ‖b‖) := by rw [hrb, pow_two, mul_assoc]
    _ = r * (ε * ‖a‖ * ‖b‖) := mul_left_comm _ _ _

#print axioms grid_pair

end Karman.Wake
