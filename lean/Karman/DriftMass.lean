import Karman.Localization
import Karman.Statement
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- Bound the change of the pencil while retaining the trial vector's mass.
Only the test vector's mass costs a factor of `1 / r`. -/
theorem drift_mass {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (Q : E →L[ℂ] E) {l r s : ℝ} {k : ℕ}
    (hl : l ∈ J) (hk : 2 ≤ k) (hr : 0.1868 * k ≤ r) (hs : |s| ≤ 0.002511 * k)
    (G M : E → ℝ) (hg : ∀ x, G x ≤ ‖x‖) (hm : ∀ x, M x ≤ ‖x‖ / r)
    (hg0 : ∀ x, 0 ≤ G x) (hm0 : ∀ x, 0 ≤ M x)
    (h : ∀ x y, ‖inner ℂ y (Q x)‖ ≤
      |l - LC| / l * G x * G y + LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ +
      (0.32 * |l - LC| + LC * 0.000002) * M x * G y + |s| * M x * M y) :
    ∀ x, ‖Q x‖ ≤ 0.00138 * ‖x‖ + 0.0215 * M x := by
  have hc : 23.464 < LC ∧ LC < 23.466 := by
    simp only [LC, ← Rat.cast_ofScientific (K := ℝ), Rat.cast_lt]
    decide +kernel
  have hcp : 0 < LC := lt_trans (by norm_num) hc.1
  have hlp : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  have hd : |l - LC| ≤ 0.006 := abs_le.mpr
    ⟨by linarith only [hl.1, hc.2], by linarith only [hl.2, hc.1]⟩
  have hdl : |l - LC| / l ≤ 0.001 :=
    (div_le_iff₀ hlp).mpr (by linarith only [hd, hl.1])
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hrp : 0 < r := by linarith only [hk', hr]
  have hsr : |s| / r ≤ 0.014 :=
    (div_le_iff₀ hrp).mpr (by linarith only [hs, hr, hk'])
  have ha : |l - LC| / l + LC * 64.75 * 0.0000002 ≤ 0.00138 := by
    linarith only [hdl, hc.2]
  have hb : 0.32 * |l - LC| + LC * 0.000002 + |s| / r ≤ 0.0215 := by
    linarith only [hd, hc.2, hsr]
  intro x
  have hmx := hm0 x
  by_cases hx : Q x = 0
  · rw [hx, norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  have ht := h x (Q x)
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at ht
  refine ht.trans ?_
  calc
    _ ≤ |l - LC| / l * ‖x‖ * ‖Q x‖ + LC * 64.75 * 0.0000002 * ‖x‖ * ‖Q x‖ +
        (0.32 * |l - LC| + LC * 0.000002) * M x * ‖Q x‖ +
        |s| * M x * (‖Q x‖ / r) := by
      refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) ?_
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (hg x) (by positivity))
          (hg _) (hg0 _) (by positivity)
      · exact mul_le_mul_of_nonneg_left (hg _) (by positivity)
      · exact mul_le_mul_of_nonneg_left (hm _) (by positivity)
    _ = ((|l - LC| / l + LC * 64.75 * 0.0000002) * ‖x‖ +
        (0.32 * |l - LC| + LC * 0.000002 + |s| / r) * M x) * ‖Q x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hb hmx)) (norm_nonneg _)

#print axioms drift_mass

end Karman.Wake
