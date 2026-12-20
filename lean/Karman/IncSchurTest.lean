import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Weighted Schur bound for the incident field -/

open MeasureTheory

namespace Karman.Wake

/-- A symmetric nonnegative kernel is bounded as a quadratic form by its
weighted row estimate. The two weighted square terms integrate equally. -/
theorem inc_schur_test {α : Type} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (f w : α → ℝ) (K : α → α → ℝ) (c : ℝ)
    (hw : ∀ x, 0 < w x) (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x y, K x y = K y x)
    (hi : Integrable (fun p : α × α => K p.1 p.2 * (f p.1)^2 * w p.2 / w p.1) (μ.prod μ))
    (hj : Integrable (fun p : α × α => K p.1 p.2 * f p.1 * f p.2) (μ.prod μ))
    (hk : ∀ᵐ x ∂μ, (∫ y, K x y * w y ∂μ) ≤ c * w x)
    (hf : Integrable (fun x => f x ^ 2) μ) :
    (∫ p : α × α, K p.1 p.2 * f p.1 * f p.2 ∂μ.prod μ) ≤ c * ∫ x, f x ^ 2 ∂μ := by
  let I (p : α × α) := K p.1 p.2 * (f p.1)^2 * w p.2 / w p.1
  let J (p : α × α) := K p.1 p.2 * f p.1 * f p.2
  change Integrable I (μ.prod μ) at hi
  change Integrable J (μ.prod μ) at hj
  have hpair : (∫ p, J p + J p ∂μ.prod μ) ≤
      ∫ p, I p + (I ∘ Prod.swap) p ∂μ.prod μ := by
    refine integral_mono (hj.fun_add hj) (hi.fun_add hi.swap) ?_
    rintro ⟨x, y⟩
    dsimp only [I, J, Function.comp_apply, Prod.swap]
    rw [hs y x]
    have hx := hw x
    have hy := hw y
    field_simp
    linarith only [mul_nonneg (hK x y) (sq_nonneg (f x * w y - f y * w x))]
  rw [integral_add hj hj, integral_add hi hi.swap] at hpair
  simp only [Function.comp_apply, integral_prod_swap I] at hpair
  have hbound : (∫ p, J p ∂μ.prod μ) ≤ ∫ p, I p ∂μ.prod μ := by
    linarith only [hpair]
  refine hbound.trans ?_
  rw [integral_prod I hi, ← integral_const_mul]
  refine integral_mono_ae hi.integral_prod_left (hf.const_mul c) ?_
  filter_upwards [hk] with x hx
  change (∫ y, K x y * f x ^ 2 * w y / w x ∂μ) ≤ c * f x ^ 2
  rw [integral_div, div_le_iff₀ (hw x)]
  calc
    _ = (∫ y, K x y * w y ∂μ) * f x ^ 2 := by
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun y => mul_right_comm (K x y) (f x ^ 2) (w y))
    _ ≤ c * w x * f x ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ = _ := mul_right_comm _ _ _

#print axioms inc_schur_test

end Karman.Wake
