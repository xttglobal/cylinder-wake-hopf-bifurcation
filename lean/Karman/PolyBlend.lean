import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Complex.Basic

namespace Karman.Wake

open Polynomial

/-- Complex linear combinations preserve the degree bound on both real components. -/
theorem poly_blend (f g : ℝ → ℂ) (α β : ℂ)
    (hf : ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
      ∀ t, f t = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I)
    (hg : ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
      ∀ t, g t = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) :
    ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
      ∀ t, α * f t + β * g t = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I := by
  obtain ⟨a, b, ha, hb, hf⟩ := hf
  obtain ⟨c, d, hc, hd, hg⟩ := hg
  have scale (r : ℝ) {p : Polynomial ℝ} (h : p.degree < 18) : (C r * p).degree < 18 := by
    rw [← smul_eq_C_mul]
    exact (degree_smul_le r p).trans_lt h
  have add {p q : Polynomial ℝ} (hp : p.degree < 18) (hq : q.degree < 18) :
      (p + q).degree < 18 := (degree_add_le p q).trans_lt (max_lt hp hq)
  have sub {p q : Polynomial ℝ} (hp : p.degree < 18) (hq : q.degree < 18) :
      (p - q).degree < 18 := (degree_sub_le p q).trans_lt (max_lt hp hq)
  refine ⟨(C α.re * a - C α.im * b) + (C β.re * c - C β.im * d),
    (C α.re * b + C α.im * a) + (C β.re * d + C β.im * c), ?_, ?_, ?_⟩
  · exact add (sub (scale _ ha) (scale _ hb)) (sub (scale _ hc) (scale _ hd))
  · exact add (add (scale _ hb) (scale _ ha)) (add (scale _ hd) (scale _ hc))
  · intro t
    apply Complex.ext <;> simp [hf, hg]

#print axioms poly_blend

end Karman.Wake
