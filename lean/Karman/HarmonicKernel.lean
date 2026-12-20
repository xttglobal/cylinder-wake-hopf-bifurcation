import Karman.Statement
import Karman.Localization
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! Kernel exclusion in the two stream spaces for harmonics two through eleven. -/

namespace Karman.Wake
open MeasureTheory Filter
open scoped InnerProduct

private theorem perturbed_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L Q : E →L[ℂ] E) {a c : ℝ} (ha : c < a)
    (hL : ∀ x, a * ‖x‖ ≤ ‖L x‖) (hQ : ‖Q‖ ≤ c) {x : E} (hx : (L + Q) x = 0) :
    x = 0 := by
  by_contra hn
  change L x + Q x = 0 at hx
  have h := hL x
  rw [eq_neg_of_add_eq_zero_left hx, norm_neg] at h
  exact (mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr hn)).not_ge
    (h.trans (Q.le_of_opNorm_le hQ x))

/-- Apply the strict comparison separately to each parity of a graph solution. -/
theorem low_kernel {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L Q : E →L[ℂ] E) (M R : F →L[ℂ] F) {a b c d : ℝ} (ha : c < a) (hb : d < b)
    (hL : ∀ x, a * ‖x‖ ≤ ‖L x‖) (hM : ∀ y, b * ‖y‖ ≤ ‖M y‖)
    (hQ : ‖Q‖ ≤ c) (hR : ‖R‖ ≤ d)
    {l : ℝ} {u : Jet ℝ} {z : ℂ} (v : Jet ℂ) (_hv : Shifted l u z v 0)
    (hsplit : ∃ x y, (L + Q) x = 0 ∧ (M + R) y = 0 ∧
      (x = 0 → y = 0 → v.u =ᵐ[dx] 0)) : v.u =ᵐ[dx] 0 := by
  obtain ⟨x, y, hx, hy, h⟩ := hsplit
  exact h (perturbed_zero L Q ha hL hQ hx) (perturbed_zero M R hb hM hR hy)

-- Pair the residual for the coefficient vector Λw with w. Complete two
-- squares to bound the residual and the trial term simultaneously.
private theorem center_arith {x y s r t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hc : 0.2936 * x^2 ≤ 1.002 * y * x + s^2)
    (hg : r^2 + (0.2 * t)^2 ≤ 0.194604 * s^2)
    (hp : s^2 ≤ r * x + t * y) : 0.07 * x ≤ y := by
  apply le_of_not_gt
  intro h
  have hx : 0 < x := by linarith only [hy, h]
  linarith only [hc, hg, hp, mul_lt_mul_of_pos_right h hx, mul_le_mul_of_nonneg_left h.le ht,
    sq_nonneg (r - 0.2 * x), sq_nonneg (0.2 * t - 0.07 * x), sq_nonneg x]

/-- At the centre we can discard the nonnegative mass shift in the augmented
Gram. The worst upper bound in both parities is .194604. The common lower
threshold .2936 is also a lower bound for the unperturbed coercivity constant.
The adjoint index implication transfers the estimate to the primal pencil. -/
theorem low_center {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {n : ℕ} (L : E →L[ℂ] E) (Λ : E →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hi : Function.Injective (L†) → Function.Surjective (L†))
    (hc : ∀ w, 0.2936 * ‖w‖^2 ≤ 1.002 * ‖(L†) w‖ * ‖w‖ + ‖Λ w‖^2)
    (hg : ∀ f, ∃ t, ‖(Λ†) f - L t‖^2 + (0.2 * ‖t‖)^2 ≤ 0.194604 * ‖f‖^2) :
    ∀ x, 0.07 * ‖x‖ ≤ ‖L x‖ := by
  have hadj (w : E) : 0.07 * ‖w‖ ≤ ‖(L†) w‖ := by
    obtain ⟨t, ht⟩ := hg (Λ w)
    refine center_arith (norm_nonneg _) (norm_nonneg _) (hc w) ht ?_
    have he : inner ℂ (Λ w) (Λ w) =
        inner ℂ ((Λ†) (Λ w) - L t) w + inner ℂ t ((L†) w) := by
      rw [inner_sub_left, Λ.adjoint_inner_left, L.adjoint_inner_right, sub_add_cancel]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_re_eq_norm, he]
    exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  have hinj : Function.Injective (L†) := by
    intro w v h
    have hw := hadj (w - v)
    rw [map_sub, h, sub_self, norm_zero] at hw
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hw]))
  intro x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨w, hw⟩ := hi hinj x
  have h := hadj w
  rw [hw] at h
  have hp := norm_inner_le_norm (𝕜 := ℂ) (L x) w
  rw [← L.adjoint_inner_right, hw, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at hp
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp
  linarith only [hp, mul_le_mul_of_nonneg_left h (norm_nonneg (L x))]

-- The mass norm costs 1/r where r = √κ. Already at k = 2 we have
-- 8κ ≥ 1, so replacing (8κ)^(-1/4) by 1 in the near-field term is safe.
private theorem low_drift {l nu r ω : ℝ} {k : ℕ} (hl : l ∈ J)
    (hnu : |nu - 8.5561| < 0.00251) (hk : 2 ≤ k) (hr : 0.186 * k ≤ r)
    (hω : |(k : ℝ) * 8.5561 - ω| ≤ 0.000001 * k) :
    |l - LC| / l + LC * 66.5 * 0.0000002 +
      (0.32 * |l - LC| + LC * 0.000002 + |(k : ℝ) * nu - ω| / r) / r ≤ 0.062 := by
  have hc : 23.46 < LC ∧ LC < 23.47 := by
    simp only [LC, ← Rat.cast_ofScientific (K := ℝ), Rat.cast_lt]
    decide +kernel
  have hlp : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  have hh : |l - LC| ≤ 0.02501 := abs_le.mpr
    ⟨by linarith only [hl.1, hc.2], by linarith only [hl.2, hc.1]⟩
  have hd : |l - LC| / l ≤ 0.00107 := (div_le_iff₀ hlp).mpr (by linarith only [hh, hl.1])
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hrp : 0 < r := by linarith only [hr, hk']
  have hn : |(k : ℝ) * nu - ω| ≤ 0.002511 * k := by
    have h := abs_sub_le ((k : ℝ) * nu) (k * 8.5561) ω
    rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ (k : ℝ) from Nat.cast_nonneg k)] at h
    linarith only [h, hω, mul_le_mul_of_nonneg_left hnu.le (Nat.cast_nonneg k)]
  have hf : |(k : ℝ) * nu - ω| / r ≤ 0.014 :=
    (div_le_iff₀ hrp).mpr (by linarith only [hn, hr, hk'])
  have hm : (0.32 * |l - LC| + LC * 0.000002 + |(k : ℝ) * nu - ω| / r) / r ≤ 0.060 :=
    (div_le_iff₀ hrp).mpr (by linarith only [hh, hc.2, hf, hr, hk'])
  linarith only [hd, hc.2, hm]

/-- Low-band input to `separated_harmonics`. The weak representation uses the
centre operators L and M and their changes Q and R. The centre tests use
the common outward bounds from the separation table in the paper and
`../karmanhopf/notes/assembly.md`. The parameters r and ω allow for the
stored mass weight and the rounded centre frequency in each comparison. -/
theorem low_band {l : ℝ} {u : Jet ℝ} (hl : l ∈ J)
    {E F : ℕ → Type}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, CompleteSpace (E k)]
    [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)] [∀ k, CompleteSpace (F k)]
    (L : ∀ k, E k →L[ℂ] E k) (M : ∀ k, F k →L[ℂ] F k)
    (Q : ∀ k, ℝ → E k →L[ℂ] E k) (R : ∀ k, ℝ → F k →L[ℂ] F k)
    {n : ℕ → ℕ} (Λ : ∀ k, E k →L[ℂ] EuclideanSpace ℂ (Fin (n k)))
    (Γ : ∀ k, F k →L[ℂ] EuclideanSpace ℂ (Fin (n k)))
    (hi : ∀ k, 2 ≤ k → k < 12 →
      (Function.Injective ((L k)†) → Function.Surjective ((L k)†)) ∧
      (Function.Injective ((M k)†) → Function.Surjective ((M k)†)))
    (hc : ∀ k, 2 ≤ k → k < 12 →
      (∀ w, 0.2936 * ‖w‖^2 ≤ 1.002 * ‖((L k)†) w‖ * ‖w‖ + ‖Λ k w‖^2) ∧
      (∀ w, 0.2936 * ‖w‖^2 ≤ 1.002 * ‖((M k)†) w‖ * ‖w‖ + ‖Γ k w‖^2))
    (hg : ∀ k, 2 ≤ k → k < 12 →
      (∀ f, ∃ t, ‖((Λ k)†) f - L k t‖^2 + (0.2 * ‖t‖)^2 ≤ 0.194604 * ‖f‖^2) ∧
      (∀ f, ∃ t, ‖((Γ k)†) f - M k t‖^2 + (0.2 * ‖t‖)^2 ≤ 0.194604 * ‖f‖^2))
    (r ω : ℕ → ℝ)
    (hw : ∀ k : ℕ, 2 ≤ k → k < 12 → 0.186 * k ≤ r k ∧
      |(k : ℝ) * 8.5561 - ω k| ≤ 0.000001 * k)
    (hd : ∀ k, 2 ≤ k → k < 12 → ∀ nu : ℝ,
      max ‖Q k nu‖ ‖R k nu‖ ≤ |l - LC| / l + LC * 66.5 * 0.0000002 +
        (0.32 * |l - LC| + LC * 0.000002 + |(k : ℝ) * nu - ω k| / r k) / r k)
    (hsplit : ∀ k : ℕ, 2 ≤ k → k < 12 → ∀ nu : ℝ, ∀ v,
      Shifted l u (k * ((l / LC * nu : ℝ) : ℂ) * Complex.I) v 0 →
      ∃ x y, (L k + Q k nu) x = 0 ∧ (M k + R k nu) y = 0 ∧
        (x = 0 → y = 0 → v.u =ᵐ[dx] 0)) :
    ∀ nu : ℝ, |nu - 8.5561| < 0.00251 → ∀ k : ℕ, 2 ≤ k → k < 12 →
      ∀ v, Shifted l u (k * ((l / LC * nu : ℝ) : ℂ) * Complex.I) v 0 → v.u =ᵐ[dx] 0 := by
  intro nu hnu k hk hk' v hv
  obtain ⟨he, ho⟩ := hi k hk hk'
  obtain ⟨ce, co⟩ := hc k hk hk'
  obtain ⟨ge, go⟩ := hg k hk hk'
  obtain ⟨hr, hω⟩ := hw k hk hk'
  obtain ⟨hQ, hR⟩ := max_le_iff.mp ((hd k hk hk' nu).trans (low_drift hl hnu hk hr hω))
  exact low_kernel (L k) (Q k nu) (M k) (R k nu) (by norm_num) (by norm_num)
    (low_center _ _ he ce ge) (low_center _ _ ho co go) hQ hR v hv (hsplit k hk hk' nu v hv)

#print axioms low_kernel
#print axioms low_center
#print axioms low_band

end Karman.Wake
