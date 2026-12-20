import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Karman.Wake

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The negative of the quarter-turn supplies the second normalized kernel vector. -/
theorem phase_quarter (L : X →L[ℝ] Y) (P Q : X →L[ℝ] ℝ)
    (R : ℝ → X →L[ℝ] X) (U : ℝ → Y →L[ℝ] Y) (v : X)
    (hp : P v = 1) (hq : Q v = 0) (hv : L v = 0)
    (hP : ∀ t x, P (R t x) = Real.cos t * P x + Real.sin t * Q x)
    (hQ : ∀ t x, Q (R t x) = Real.cos t * Q x - Real.sin t * P x)
    (hT : ∀ t x, U t (L x) = L (R t x)) :
    let w := -(R (Real.pi / 2) v)
    P w = 0 ∧ Q w = 1 ∧ L w = 0 := by
  simp [hP, hQ, hp, hq, ← hT, hv]

/-- When the two phase vectors span the kernel, a half-turn negates the first. -/
theorem phase_odd (L : X →L[ℝ] Y) (P Q : X →L[ℝ] ℝ)
    (R : ℝ → X →L[ℝ] X) (U : ℝ → Y →L[ℝ] Y) (v : X)
    (hp : P v = 1) (hq : Q v = 0) (hv : L v = 0)
    (hP : ∀ t x, P (R t x) = Real.cos t * P x + Real.sin t * Q x)
    (hQ : ∀ t x, Q (R t x) = Real.cos t * Q x - Real.sin t * P x)
    (hT : ∀ t x, U t (L x) = L (R t x))
    (hk : ∀ x, L x = 0 → ∃ a b : ℝ, x = a • v + b • (-(R (Real.pi / 2) v))) :
    R Real.pi v = -v := by
  obtain ⟨hpw, hqw, _⟩ := phase_quarter L P Q R U v hp hq hv hP hQ hT
  obtain ⟨a, b, hx⟩ := hk (R Real.pi v) (by rw [← hT, hv, map_zero])
  have ha : a = -1 := by
    simpa only [hP Real.pi v, Real.cos_pi, Real.sin_pi, map_add, map_smul,
      smul_eq_mul, hp, hq, hpw, mul_one, mul_zero, add_zero] using (congrArg P hx).symm
  have hb : b = 0 := by
    simpa only [hQ Real.pi v, Real.cos_pi, Real.sin_pi, map_add, map_smul,
      smul_eq_mul, hp, hq, hqw, mul_one, mul_zero, zero_add, sub_zero] using (congrArg Q hx).symm
  rw [hx, ha, hb, neg_one_smul, zero_smul, add_zero]

#print axioms phase_quarter
#print axioms phase_odd

end Karman.Wake
