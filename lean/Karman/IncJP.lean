import Karman.IncJac
import Mathlib.Analysis.Complex.Exponential

namespace Karman.Wake

private theorem inc_jp_factor {j a c u p z : ℝ} (hj : 0 ≤ j) (h : j*a^2 ≤ c)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hz : z = a*u*p) : j*z^2 ≤ c*p^2 := by
  rw [hz, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (mul_le_of_le_one_right (mul_nonneg hj (sq_nonneg _)) (pow_le_one₀ hu hu')).trans h

/-- Jacobian-weighted squares of the six normalized Gaussian and potential terms. -/
theorem inc_jp (l t y : ℝ) (hl : 23.44 ≤ l) (ht : 1600 ≤ t) :
    let r := t+2*y^2/l
    let j := 2*(l*t+2*y^2)/(l*Real.sqrt (l*t+y^2))
    let x := Real.sqrt (Real.sqrt t)
    let g := Real.exp (-(y^2))
    let b := 1 / Real.sqrt (1+2*y^2)
    let d := 0.414 * (1+y^2/18000)
    j * (x*g/Real.sqrt r)^2 ≤ d*Real.exp (-2*y^2) ∧
    j * (x*t*(1+2*y^2)*g/(r*Real.sqrt r))^2 ≤ d*(1+2*y^2)^2*Real.exp (-2*y^2) ∧
    j * (x^3*|y| * g/r)^2 ≤ d*y^2*Real.exp (-2*y^2) ∧
    j * (x*b/r)^2 ≤ (0.59/1600)*(1+2*y^2)⁻¹ ∧
    j * (x*t*b/r^2)^2 ≤ (0.59/1600)*(1+2*y^2)⁻¹ ∧
    j * (x^3*b^2/(r*Real.sqrt r))^2 ≤ (0.59/1600)*((1+2*y^2)^2)⁻¹ := by
  intro r j x g b d
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have htr : t ≤ r := le_add_of_nonneg_right (by positivity)
  have hr : 0 < r := ht0.trans_le htr
  have hj : 0 ≤ j := by unfold j; positivity
  have hx : x^2 ≤ Real.sqrt r := by
    unfold x
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt htr
  have base (c : ℝ) (hc : 0 ≤ c) (h : j ≤ c * Real.sqrt r) :
      j * (x / Real.sqrt r)^2 ≤ c := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), sq (Real.sqrt r), ← mul_assoc]
    exact mul_le_mul h hx (sq_nonneg x) (by positivity)
  obtain ⟨hj₁, hj₂⟩ := inc_jac l t y hl ht
  have hg₀ := base d (by unfold d; positivity) (by
    unfold d
    rw [mul_right_comm]
    exact hj₂)
  have hb₀ : j * (x/r)^2 ≤ 0.59/1600 := by
    calc
      _ = j * (x / Real.sqrt r)^2 / r := by
        rw [div_pow, div_pow, Real.sq_sqrt hr.le, mul_div_assoc j, div_div, sq r]
      _ ≤ _ := div_le_div₀ (by norm_num) (base 0.59 (by norm_num) hj₁)
        (by norm_num) (ht.trans htr)
  have hu : t/r ≤ 1 := (div_le_one hr).2 htr
  have hv : x^2/Real.sqrt r ≤ 1 := (div_le_one (by positivity)).2 hx
  have hg : g^2 = Real.exp (-2*y^2) := by
    unfold g
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hb : b^2 = (1+2*y^2)⁻¹ := by
    unfold b
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]
  have hb₄ : (b^2)^2 = ((1+2*y^2)^2)⁻¹ := by rw [hb, inv_pow]
  rw [← hg, ← hb, ← hb₄]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply inc_jp_factor hj hg₀ zero_le_one le_rfl
    ring
  · calc
      _ ≤ d * ((1+2*y^2)*g)^2 := by
        apply inc_jp_factor hj hg₀ (by positivity) hu
        rw [div_mul_div_comm, mul_comm (Real.sqrt r) r]
        ring
      _ = _ := by rw [mul_pow, ← mul_assoc d]
  · calc
      _ ≤ d * (|y| * g)^2 := by
        apply inc_jp_factor hj hg₀ (by positivity) hv
        rw [div_mul_div_comm, Real.mul_self_sqrt hr.le]
        ring
      _ = _ := by rw [mul_pow, sq_abs, ← mul_assoc d]
  · apply inc_jp_factor hj hb₀ zero_le_one le_rfl
    ring
  · apply inc_jp_factor hj hb₀ (by positivity) hu
    rw [div_mul_div_comm, ← sq r]
    ring
  · apply inc_jp_factor hj hb₀ (by positivity) hv
    rw [div_mul_div_comm]
    ring

#print axioms inc_jp

end Karman.Wake
