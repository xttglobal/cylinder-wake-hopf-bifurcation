import Karman.IncSub
import Karman.IncMTri
import Karman.IncPT
import Karman.IncMGauss
import Karman.IncMPot
import Karman.IncJP

/-! Transverse norm bound for the first component of the incident wake. -/

open Real MeasureTheory

namespace Karman.Wake

theorem slice_pu (l t : ℝ) (hl : 23.44 ≤ l) (ht : 1600 ≤ t) (u v w : ℝ → ℝ)
    (h : ∀ y : ℝ, let r := t+2*y^2/l
                  let g := Real.exp (-(y^2))
                  let b := 1 / √(1+2*y^2)
                  let z := 2*y*√(l*t+y^2)/l
                  |u z| ≤ 1.94*g/√r+(0.230+3.42*b)/r ∧
                  |v z| ≤ 0.966*(1+2*y^2)*g/(r*√r)+(0.234+5.18*b)/r^2 ∧
                  |w z| ≤ 9.4*|y| *g/r+0.234/r^2+33.21*b^2/(r*√r)) :
    √(∫ z : ℝ, (√(√t)*u z)^2) ≤ 1.94*√(0.414*√(π/2)*(1+1/72000)) +
        0.230*√π/√40 + 3.42*√(0.59*π/√2)/40 := by
  let x := √(√t)
  let r := fun y : ℝ => t+2*y^2/l
  let z := fun y : ℝ => 2*y*√(l*t+y^2)/l
  let j := fun y : ℝ => 2*(l*t+2*y^2)/(l*√(l*t+y^2))
  let g := fun y : ℝ => Real.exp (-(y^2))
  let b := fun y : ℝ => 1 / √(1+2*y^2)
  have hsq (y a : ℝ) : (√(j y)*a)^2 = j y*a^2 := by
    have hl₀ : 0 < l := lt_of_lt_of_le (by norm_num) hl
    have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht
    rw [mul_pow, sq_sqrt (show 0 ≤ j y by unfold j; positivity)]
  have hsub : (∫ s : ℝ, (√(√t)*u s)^2) = ∫ y, (√(j y)*(x*u (z y)))^2 := by
    rw [inc_sub l t hl ht (fun s => (√(√t)*u s)^2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hsq y (x*u (z y))).symm)
  rw [hsub, mul_div_assoc (0.230 : ℝ), mul_div_assoc (3.42 : ℝ)]
  refine inc_mtri (fun y => √(j y)*(x*u (z y)))
    (fun y => √(j y)*(x*g y/√(r y)))
    (fun y => √(j y)*(x/√(t^2+z y^2)))
    (fun y => √(j y)*(x*b y/r y))
    (fun y => 0.414*(1+y^2/18000)*Real.exp (-2*y^2))
    (fun y => j y*(x/√(t^2+z y^2))^2)
    (fun y => (0.59/1600)*(1+2*y^2)⁻¹)
    1.94 0.230 3.42 (√(0.414*√(π/2)*(1+1/72000))) (√π/√40) (√(0.59*π/√2)/40)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) (by positivity)
    inc_mgauss.1 (inc_mpot l t hl ht).1 inc_mgauss.2.2.2.1 ?_ ?_
  · intro y
    have hj := inc_jp l t y hl ht
    exact ⟨(hsq y _).trans_le hj.1, (hsq y _).le, (hsq y _).trans_le hj.2.2.2.1⟩
  · intro y
    exact (inc_pt l t y (u (z y)) (v (z y)) (w (z y)) hl ht
      (h y).1 (h y).2.1 (h y).2.2).1

#print axioms slice_pu

end Karman.Wake
