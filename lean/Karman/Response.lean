import Karman.Cubic
import Karman.Numerator

/-!
# Cubic response in physical units

The three mean terms and the second harmonic share the same change of
units. Its phase sends the reference pairing to its positive modulus.
-/

namespace Karman.Wake

/-- Rotate a paired output into the reference frame and express it in millionths. -/
noncomputable def rotate (x : ℂ) : ℂ :=
  let m := Real.sqrt (0.01336003^2 + 0.00066265^2)
  let γ : ℂ := ⟨0.01336003/m,-0.00066265/m⟩
  γ * (1000000 * x)

private theorem response_identity (l D A B C H : ℂ) :
    let m := Real.sqrt (0.01336003^2 + 0.00066265^2)
    let d : ℂ := ⟨0.01336003,0.00066265⟩
    l * (rotate A + rotate B + rotate C + rotate H) /
      (1000000 * (m : ℂ) * (1 + (D / d - 1))) = l * (A+B+C+H) / D := by
  intro m d
  let γ : ℂ := ⟨0.01336003/m,-0.00066265/m⟩
  have hγ : γ * d = (m : ℂ) := by
    apply Complex.ext
    · have hm2 : m ^ 2 = 0.01336003^2 + 0.00066265^2 := Real.sq_sqrt (by norm_num)
      rw [Complex.mul_re, Complex.ofReal_re]
      dsimp only [γ, d]
      rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, ← sub_div, neg_mul, sub_neg_eq_add,
        ← sq, ← sq, ← hm2, sq, mul_self_div_self]
    · rw [Complex.mul_im, Complex.ofReal_im]
      dsimp only [γ, d]
      ring
  have hm : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))
  obtain ⟨hγ₀, hd₀⟩ := mul_ne_zero_iff.mp (hγ ▸ hm : γ * d ≠ 0)
  have hden : 1000000 * (m : ℂ) * (1 + (D / d - 1)) = (γ * 1000000) * D := by
    rw [add_comm 1, sub_add_cancel, ← hγ, mul_assoc, mul_assoc γ, mul_div_cancel₀ _ hd₀]
    ring
  have hnum : l * (rotate A + rotate B + rotate C + rotate H) =
      (γ * 1000000) * (l * (A+B+C+H)) := by
    change l * (γ * (1000000 * A) + γ * (1000000 * B) +
      γ * (1000000 * C) + γ * (1000000 * H)) = _
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hγ₀ (by norm_num))]

/-- Enclose the physical cubic response from the mean and harmonic pairings. -/
theorem response_bounds {l : ℝ} {D A B C H : ℂ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762)
    (hd : ‖D / (⟨0.01336003,0.00066265⟩:ℂ) - 1‖ < 0.00602)
    (ha : |(rotate A).re - 1.74215| ≤ 0.12) (hb : |(rotate A).im + 6.2822| ≤ 1.36)
    (hc : |(rotate B).re| ≤ 0.042) (he : |(rotate B).im| ≤ 0.21)
    (hr : ‖rotate C‖ ≤ 0.4161 + 16.41*0.0026 + 0.00628*0.154 + 0.00821*0.0000004)
    (hh : ‖1000000 * H - ⟨-0.05024,-0.167052⟩‖ ≤ 0.1161) :
    let g := (l:ℂ) * (A+B+C+H) / D
    g.re ∈ Set.Ioo 0.00156494 0.0043421 ∧ -g.im ∈ Set.Ioo 0.0074500 0.0151670 := by
  have hz := rotated_bounds ha hb hc he hr hh
  dsimp only
  rw [← response_identity (l : ℂ) D A B C H]
  exact cubic_bounds hl hd hz.1 hz.2

#print axioms response_bounds

end Karman.Wake
