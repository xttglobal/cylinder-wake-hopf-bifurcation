import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Transfer of a rotated lower form from the centre operator to a perturbation

`paper.tex` §14.1 ("A finite rank correction", the lines from "Then, with unmarked norms in V_κ" to (rotate)): the
rotated lower form is proved for the centre operator A (λ = λ_c, g = 0, μ̂ = iω), with two reserves l_g‖∇v‖² and
l_m‖v‖₂² kept aside, and the comparison |⟨(𝓛 − A)x, w⟩| ≤ (D‖x‖ + M‖x‖₂)‖w‖ then moves it to 𝓛: "In the rotated real
part subtract dD_c‖v‖² and l_g‖∇v‖² + l_m‖v‖₂². The last two coefficients cover d(D − D_c) + θ and d²W²/(4θ) plus dn."

Here that step is a statement about operators on a complex inner product space, with g, m any nonnegative functions
(in use: the gradient and mass seminorms ‖γ·‖, ‖ι·‖). The perturbation is split as `R₁ + R₂`: `R₁` the part bounded
by `Dc‖x‖‖y‖` (the steady correction inside r < 1600 through the fourth norm), which the binder keeps as the explicit
remainder `z`; `R₂` the rest, bounded by `D' g g + W m g + n m m`, which the reserves absorb (Young with θ on W m g).
-/

noncomputable section
namespace Karman.Wake
namespace Centre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Young's inequality in the form used: ‖d‖·W·m·g ≤ θ g² + ‖d‖² W² m² / (4θ). -/
lemma young_dWmg {a W m g θ : ℝ} (hθ : 0 < θ) :
    a * W * m * g ≤ θ * g ^ 2 + a ^ 2 * W ^ 2 / (4 * θ) * m ^ 2 := by
  have h4 : 0 < 4 * θ := by linarith
  have key : 4 * θ * (a * W * m * g) ≤ 4 * θ * (θ * g ^ 2 + a ^ 2 * W ^ 2 / (4 * θ) * m ^ 2) := by
    have e : 4 * θ * (θ * g ^ 2 + a ^ 2 * W ^ 2 / (4 * θ) * m ^ 2) =
        4 * θ ^ 2 * g ^ 2 + a ^ 2 * W ^ 2 * m ^ 2 := by
      field_simp
    rw [e]
    nlinarith [sq_nonneg (2 * θ * g - a * W * m)]
  exact le_of_mul_le_mul_left key h4

/-- **Lower form transfer.** If `Aop = B + R₁ + R₂`, `R₁` is bounded by `Dc` on the diagonal, `R₂` satisfies the
comparison with constants `D', W, n`, the reserves cover `‖d‖D' + θ` and `‖d‖²W²/(4θ) + ‖d‖n`, and the centre `B`
has the rotated lower form with those reserves, then `Aop` has the rotated lower form with remainder `z`,
`‖z‖ ≤ Dc‖w‖²`. -/
theorem lower_of_centre {n : ℕ} (B Aop R₁ R₂ : E →L[ℂ] E) (hA : Aop = B + R₁ + R₂)
    (Λ : E →L[ℂ] EuclideanSpace ℂ (Fin n)) (g m : E → ℝ) (hg : ∀ v, 0 ≤ g v) (hm : ∀ v, 0 ≤ m v)
    (d : ℂ) {c Dc D' W nn θ lg lm : ℝ} (hθ : 0 < θ)
    (hR₁ : ∀ w, ‖inner ℂ w (R₁ w)‖ ≤ Dc * ‖w‖ ^ 2)
    (hR₂ : ∀ v w, ‖inner ℂ w (R₂ v)‖ ≤ D' * g v * g w + W * m v * g w + nn * m v * m w)
    (hlg : ‖d‖ * D' + θ ≤ lg) (hlm : ‖d‖ ^ 2 * W ^ 2 / (4 * θ) + ‖d‖ * nn ≤ lm)
    (hcentre : ∀ w, c * ‖w‖ ^ 2 + lg * g w ^ 2 + lm * m w ^ 2 ≤ (d * inner ℂ w (B w)).re + ‖Λ w‖ ^ 2) :
    ∀ w, ∃ z : ℂ, ‖z‖ ≤ Dc * ‖w‖ ^ 2 ∧ c * ‖w‖ ^ 2 ≤ (d * (inner ℂ w (Aop w) + z)).re + ‖Λ w‖ ^ 2 := by
  intro w
  refine ⟨-inner ℂ w (R₁ w), by rw [norm_neg]; exact hR₁ w, ?_⟩
  have hsplit : d * (inner ℂ w (Aop w) + -inner ℂ w (R₁ w)) =
      d * inner ℂ w (B w) + d * inner ℂ w (R₂ w) := by
    rw [hA]
    simp only [ContinuousLinearMap.add_apply, inner_add_right]
    ring
  rw [hsplit, Complex.add_re]
  have hre : -(‖d‖ * (D' * g w * g w + W * m w * g w + nn * m w * m w)) ≤
      (d * inner ℂ w (R₂ w)).re := by
    have h1 : -‖d * inner ℂ w (R₂ w)‖ ≤ (d * inner ℂ w (R₂ w)).re := by
      have := Complex.abs_re_le_norm (d * inner ℂ w (R₂ w))
      linarith [neg_abs_le (d * inner ℂ w (R₂ w)).re]
    have h2 : ‖d * inner ℂ w (R₂ w)‖ ≤ ‖d‖ * (D' * g w * g w + W * m w * g w + nn * m w * m w) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hR₂ w w) (norm_nonneg d)
    linarith
  have hy := young_dWmg (a := ‖d‖) (W := W) (m := m w) (g := g w) hθ
  have hc := hcentre w
  have hgw := hg w
  have hmw := hm w
  have hdn : 0 ≤ ‖d‖ := norm_nonneg d
  have e1 : ‖d‖ * (D' * g w * g w + W * m w * g w + nn * m w * m w) =
      (‖d‖ * D') * g w ^ 2 + ‖d‖ * W * m w * g w + (‖d‖ * nn) * m w ^ 2 := by ring
  have hg2 : (‖d‖ * D' + θ) * g w ^ 2 ≤ lg * g w ^ 2 :=
    mul_le_mul_of_nonneg_right hlg (sq_nonneg _)
  have hm2 : (‖d‖ ^ 2 * W ^ 2 / (4 * θ) + ‖d‖ * nn) * m w ^ 2 ≤ lm * m w ^ 2 :=
    mul_le_mul_of_nonneg_right hlm (sq_nonneg _)
  nlinarith

/-- **Comparison transfer.** With the same split, the comparison of `Aop` with the centre `B`. -/
theorem compare_of_split (B Aop R₁ R₂ : E →L[ℂ] E) (hA : Aop = B + R₁ + R₂) (g m : E → ℝ)
    {Dc D' W nn : ℝ} (hR₁ : ∀ v w, ‖inner ℂ w (R₁ v)‖ ≤ Dc * ‖v‖ * ‖w‖)
    (hR₂ : ∀ v w, ‖inner ℂ w (R₂ v)‖ ≤ D' * g v * g w + W * m v * g w + nn * m v * m w) :
    ∀ x y, ‖inner ℂ y ((Aop - B) x)‖ ≤ D' * g x * g y + Dc * ‖x‖ * ‖y‖ + W * m x * g y + nn * m x * m y := by
  intro x y
  have h : (Aop - B) x = R₁ x + R₂ x := by
    rw [hA]; simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply]; abel
  rw [h, inner_add_right]
  refine (norm_add_le _ _).trans ?_
  linarith [hR₁ x y, hR₂ x y]

/-- **Lower form transfer with an exact imaginary mass term** (k ≥ 2, paper §14.1: "δn for purely imaginary
frequency changes"). Here `Aop = B + R₁ + R₂ + (s·i)•N` with `N` a positive form (⟨w, Nw⟩ = m(w)², real) and `s`
real: its rotated real part is −(Im d)·s·m(w)², so it costs |Im d|·|s| on the mass reserve instead of ‖d‖·|s|. -/
theorem lower_of_centre_imag {n : ℕ} (B Aop R₁ R₂ N : E →L[ℂ] E) (s : ℝ)
    (hA : Aop = B + R₁ + R₂ + ((s : ℂ) * Complex.I) • N)
    (Λ : E →L[ℂ] EuclideanSpace ℂ (Fin n)) (g m : E → ℝ) (hg : ∀ v, 0 ≤ g v) (hm : ∀ v, 0 ≤ m v)
    (hN : ∀ w, inner ℂ w (N w) = ((m w ^ 2 : ℝ) : ℂ))
    (d : ℂ) {c Dc D' W nn θ lg lm : ℝ} (hθ : 0 < θ)
    (hR₁ : ∀ w, ‖inner ℂ w (R₁ w)‖ ≤ Dc * ‖w‖ ^ 2)
    (hR₂ : ∀ v w, ‖inner ℂ w (R₂ v)‖ ≤ D' * g v * g w + W * m v * g w + nn * m v * m w)
    (hlg : ‖d‖ * D' + θ ≤ lg) (hlm : ‖d‖ ^ 2 * W ^ 2 / (4 * θ) + ‖d‖ * nn + |d.im| * |s| ≤ lm)
    (hcentre : ∀ w, c * ‖w‖ ^ 2 + lg * g w ^ 2 + lm * m w ^ 2 ≤ (d * inner ℂ w (B w)).re + ‖Λ w‖ ^ 2) :
    ∀ w, ∃ z : ℂ, ‖z‖ ≤ Dc * ‖w‖ ^ 2 ∧ c * ‖w‖ ^ 2 ≤ (d * (inner ℂ w (Aop w) + z)).re + ‖Λ w‖ ^ 2 := by
  set B' := B + ((s : ℂ) * Complex.I) • N with hB'
  have hA' : Aop = B' + R₁ + R₂ := by rw [hA, hB']; abel
  refine lower_of_centre B' Aop R₁ R₂ hA' Λ g m hg hm d (lm := lm - |d.im| * |s|) hθ hR₁ hR₂ hlg
    (by linarith) (fun w => ?_)
  have hre : (d * inner ℂ w (B' w)).re =
      (d * inner ℂ w (B w)).re - d.im * s * m w ^ 2 := by
    rw [hB', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
      inner_smul_right, hN, mul_add, Complex.add_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hb : -(|d.im| * |s|) * m w ^ 2 ≤ -(d.im * s) * m w ^ 2 := by
    have h1 : d.im * s ≤ |d.im| * |s| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [sq_nonneg (m w)]
  have hc := hcentre w
  rw [hre]
  nlinarith

/-- The diagonal bound of `R₁` from its bilinear bound. -/
lemma diag_of_bilin (R₁ : E →L[ℂ] E) {Dc : ℝ} (hR₁ : ∀ v w, ‖inner ℂ w (R₁ v)‖ ≤ Dc * ‖v‖ * ‖w‖) :
    ∀ w, ‖inner ℂ w (R₁ w)‖ ≤ Dc * ‖w‖ ^ 2 := fun w => by
  rw [pow_two, ← mul_assoc]; exact hR₁ w w

end Centre
end Karman.Wake
