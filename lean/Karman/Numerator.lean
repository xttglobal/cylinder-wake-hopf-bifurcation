import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum

/-!
# Rotated cubic numerator

Rotate the second harmonic disc into the coordinates of the mean terms.
The rotation preserves its radius, so the two disc errors can be bounded
together before taking either coordinate.
-/

namespace Karman.Wake

/-- Both coordinates of the rotated centre have negative numerators. -/
private theorem negative_quotient {m a p q : ℝ} (hm : 0.013376453 < m)
    (hM : m < 0.013376454) (hp : p < 0) (hq : q < 0)
    (hlo : p * 0.013376453 < a) (hhi : a < q * 0.013376454) :
    a / m ∈ Set.Ioo p q := by
  have hpos : 0 < m := lt_trans (by norm_num) hm
  exact ⟨(lt_div_iff₀ hpos).mpr ((mul_lt_mul_of_neg_left hm hp).trans hlo),
    (div_lt_iff₀ hpos).mpr (hhi.trans (mul_lt_mul_of_neg_left hM hq))⟩

private theorem rotated_center :
    let m := Real.sqrt (0.01336003^2 + 0.00066265^2)
    let γ : ℂ := ⟨0.01336003/m,-0.00066265/m⟩
    let d : ℂ := ⟨-0.05024,-0.167052⟩
    ‖γ‖ = 1 ∧ (γ * d).re ∈ Set.Ioo (-0.05845384) (-0.05845382) ∧
      (γ * d).im ∈ Set.Ioo (-0.16435809) (-0.16435807) := by
  intro m γ d
  have hm : 0.013376453 < m := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hM : m < 0.013376454 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hm2 : m ^ 2 = 0.01336003^2 + 0.00066265^2 := Real.sq_sqrt (by norm_num)
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    dsimp only [γ]
    rw [div_pow, div_pow, neg_sq, ← add_div, hm2, div_self (by norm_num), Real.sqrt_one]
  · rw [Complex.mul_re]
    dsimp only [γ, d]
    rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, ← sub_div]
    apply negative_quotient hm hM <;> norm_num
  · rw [Complex.mul_im]
    dsimp only [γ, d]
    rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, ← add_div]
    apply negative_quotient hm hM <;> norm_num

private theorem numerator_coordinate {u v e d c r s a b p q : ℝ}
    (hu : |u - c| ≤ r) (hv : |v| ≤ s) (he : |e| ≤ 0.575833124)
    (hd : d ∈ Set.Ioo a b)
    (hp : p < -r + c + -s + -0.575833124 + a)
    (hq : r + c + s + 0.575833124 + b < q) :
    u + v + e + d ∈ Set.Ioo p q := by
  obtain ⟨u₁, u₂⟩ := abs_le.mp hu
  obtain ⟨v₁, v₂⟩ := abs_le.mp hv
  obtain ⟨e₁, e₂⟩ := abs_le.mp he
  have lo := add_le_add (add_le_add (le_sub_iff_add_le.mp u₁) v₁) e₁
  have hi := add_le_add (add_le_add (sub_le_iff_le_add.mp u₂) v₂) e₂
  exact ⟨hp.trans_le (add_le_add lo hd.1.le), (add_le_add hi hd.2.le).trans_lt hq⟩

/-- Enclose the real and negative imaginary parts in the units of the paired outputs. -/
theorem rotated_bounds {U V R D : ℂ}
    (hu : |U.re - 1.74215| ≤ 0.12) (hv : |U.im + 6.2822| ≤ 1.36)
    (hf : |V.re| ≤ 0.042) (hg : |V.im| ≤ 0.21)
    (hr : ‖R‖ ≤ 0.4161 + 16.41*0.0026 + 0.00628*0.154 + 0.00821*0.0000004)
    (hd : ‖D - ⟨-0.05024,-0.167052⟩‖ ≤ 0.1161) :
    let m := Real.sqrt (0.01336003^2 + 0.00066265^2)
    let γ : ℂ := ⟨0.01336003/m,-0.00066265/m⟩
    let z := U + V + R + γ * D
    z.re ∈ Set.Ioo 0.9458630 2.4215294 ∧ -z.im ∈ Set.Ioo 4.3007249 8.5923913 := by
  intro m γ z
  let d : ℂ := ⟨-0.05024,-0.167052⟩
  let E := R + γ * (D - d)
  obtain ⟨hγ, hx, hy⟩ := rotated_center
  have hE : ‖E‖ ≤ 0.575833124 := by
    refine (norm_add_le R (γ * (D - d))).trans ?_
    rw [Complex.norm_mul, hγ, one_mul]
    exact (add_le_add hr hd).trans (by norm_num)
  have hz : z = U + V + E + γ * d := by
    simp only [z, E, mul_sub, add_assoc, sub_add_cancel]
  rw [hz]
  simp only [Complex.add_re, Complex.add_im]
  constructor
  · exact numerator_coordinate hu hf ((Complex.abs_re_le_norm E).trans hE) hx
      (by norm_num) (by norm_num)
  · have hu' : |U.im - -6.2822| ≤ 1.36 := by rwa [sub_neg_eq_add]
    have hi : U.im + V.im + E.im + (γ * d).im ∈ Set.Ioo (-8.5923913) (-4.3007249) :=
      numerator_coordinate hu' hg ((Complex.abs_im_le_norm E).trans hE) hy
        (by norm_num) (by norm_num)
    exact ⟨lt_neg.mp hi.2, neg_lt.mp hi.1⟩

#print axioms rotated_bounds

end Karman.Wake
