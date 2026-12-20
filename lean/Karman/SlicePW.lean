import Karman.IncSub
import Karman.IncMTri
import Karman.IncPT
import Karman.IncMGauss
import Karman.IncMPot
import Karman.IncJP

/-! Transverse squared norm estimate for the third incident component. -/

namespace Karman.Wake

open Real MeasureTheory

theorem slice_pw (l t : ℝ) (hl : 23.44 ≤ l) (ht : 1600 ≤ t) (u v w : ℝ → ℝ)
    (h : ∀ y : ℝ, let r := t+2*y^2/l
                  let g := Real.exp (-(y^2))
                  let b := 1 / √(1+2*y^2)
                  let z := 2*y*√(l*t+y^2)/l
                  |u z| ≤ 1.94*g/√r+(0.230+3.42*b)/r ∧
                  |v z| ≤ 0.966*(1+2*y^2)*g/(r*√r)+(0.234+5.18*b)/r^2 ∧
                  |w z| ≤ 9.4*|y| * g/r+0.234/r^2+33.21*b^2/(r*√r)) :
    √(∫ z : ℝ, (√(√t)^3*w z)^2) ≤
      9.4*√(0.414*√(π/2)*(1/4+3/(16*18000))) +
        0.234*√(π/2)/(40*√40) + 33.21*√(0.59*π/(2*√2))/40 := by
  let x := √(√t)
  let r := fun y : ℝ => t+2*y^2/l
  let z := fun y : ℝ => 2*y*√(l*t+y^2)/l
  let j := fun y : ℝ => 2*(l*t+2*y^2)/(l*√(l*t+y^2))
  let b := fun y : ℝ => 1 / √(1+2*y^2)
  have jsq (y a : ℝ) : (√(j y)*a)^2 = j y * a^2 := by
    have hl₀ : 0 < l := lt_of_lt_of_le (by norm_num) hl
    have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht
    rw [mul_pow, sq_sqrt (by unfold j; positivity)]
  have sub : (∫ s : ℝ, (x^3*w s)^2) = ∫ y, (√(j y)*(x^3*w (z y)))^2 := by
    simp_rw [jsq]
    exact inc_sub l t hl ht (fun s => (x^3*w s)^2)
  rw [sub, mul_div_assoc (0.234 : ℝ), mul_div_assoc (33.21 : ℝ)]
  obtain ⟨_, _, hi, _, hq⟩ := inc_mgauss
  have hL := (inc_mpot l t hl ht).2.2
  refine inc_mtri (fun y => √(j y)*(x^3*w (z y)))
    (fun y => √(j y)*(x^3*|y| * Real.exp (-(y^2))/r y))
    (fun y => √(j y)*(x^3/(t^2+z y^2)))
    (fun y => √(j y)*(x^3*b y^2/(r y*√(r y))))
    (fun y => 0.414*(1+y^2/18000)*y^2*Real.exp (-2*y^2))
    (fun y => j y*(x^3/(t^2+z y^2))^2)
    (fun y => (0.59/1600)*((1+2*y^2)^2)⁻¹)
    9.4 0.234 33.21 _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by positivity) hi hL hq ?_ ?_
  · intro y
    obtain ⟨_, _, hg, _, _, hp⟩ := inc_jp l t y hl ht
    rw [jsq, jsq, jsq]
    exact ⟨hg, le_rfl, hp⟩
  · intro y
    obtain ⟨hu, hv, hw⟩ := h y
    exact (inc_pt l t y (u (z y)) (v (z y)) (w (z y)) hl ht hu hv hw).2.2

#print axioms slice_pw

end Karman.Wake
