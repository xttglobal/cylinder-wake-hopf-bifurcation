import Karman.IncSub
import Karman.IncMTri
import Karman.IncPT
import Karman.IncMGauss
import Karman.IncMPot
import Karman.IncJP

open Real MeasureTheory

namespace Karman.Wake

/-- The transverse L² estimate for the scaled second incident component. -/
theorem slice_pv (l t : ℝ) (hl : 23.44 ≤ l) (ht : 1600 ≤ t) (u v w : ℝ → ℝ)
    (h : ∀ y : ℝ, let r := t+2*y^2/l
                  let g := Real.exp (-(y^2))
                  let b := 1 / √(1+2*y^2)
                  let z := 2*y*√(l*t+y^2)/l
                  |u z| ≤ 1.94*g/√r+(0.230+3.42*b)/r ∧
                  |v z| ≤ 0.966*(1+2*y^2)*g/(r*√r)+(0.234+5.18*b)/r^2 ∧
                  |w z| ≤ 9.4*|y| * g/r+0.234/r^2+33.21*b^2/(r*√r)) :
    √(∫ z : ℝ, (√(√t)*t*v z)^2) ≤
      0.966*√(0.414*√(π/2)*(2.75+(1/4+4*3/16+4*15/64)/18000)) +
        0.234*√(π/2)/√40 + 5.18*√(0.59*π/√2)/40 := by
  let x := √(√t)
  let z := fun y : ℝ => 2*y*√(l*t+y^2)/l
  let j := fun y : ℝ => 2*(l*t+2*y^2)/(l*√(l*t+y^2))
  let r := fun y : ℝ => t+2*y^2/l
  have hj (y a : ℝ) : (√(j y)*a)^2 = j y*a^2 := by
    have hl₀ : 0 < l := lt_of_lt_of_le (by norm_num) hl
    have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht
    rw [mul_pow, sq_sqrt (by unfold j; positivity)]
  let f := fun y => √(j y)*(x*t*v (z y))
  have hsub : (∫ z : ℝ, (x*t*v z)^2) = ∫ y, f y^2 := by
    rw [inc_sub l t hl ht (fun z => (x*t*v z)^2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hj y _).symm)
  rw [hsub, mul_div_assoc (0.234 : ℝ), mul_div_assoc (5.18 : ℝ)]
  refine inc_mtri f
    (fun y => √(j y)*(x*t*(1+2*y^2)*Real.exp (-(y^2))/(r y*√(r y))))
    (fun y => √(j y)*(x*t/(t^2+z y^2)))
    (fun y => √(j y)*(x*t*(1/√(1+2*y^2))/(r y)^2))
    _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by positivity)
    inc_mgauss.2.1 (inc_mpot l t hl ht).2.1 inc_mgauss.2.2.2.1 ?_ ?_
  · intro y
    rw [hj, hj, hj]
    have hy := inc_jp l t y hl ht
    exact ⟨hy.2.1, le_rfl, hy.2.2.2.2.1⟩
  · intro y
    obtain ⟨hu, hv, hw⟩ := h y
    exact (inc_pt l t y (u (z y)) (v (z y)) (w (z y)) hl ht hu hv hw).2.1

#print axioms slice_pv

end Karman.Wake
