import Karman.IncLongPrice
import Karman.IncJumpPrice
import Karman.IncProductPrice
import Karman.IncCutValues
import Karman.IncJumpSymbol

namespace Karman.Wake
open MeasureTheory Set
open scoped Real

/-- The low part, derivative of the cutoff, longitudinal derivative, two product
terms and jump. The hypotheses are the squared Fourier envelopes, with the
cutoff, jump and integration in frequency left unevaluated. -/
theorem inc_fourier_price (l R J : ℝ) (hl : 0 < l) (hr : 0 ≤ R)
    (parts : ∃ (x y z v q u : ℝ) (f g h a b j : ℝ → ℝ),
      J ≤ x+y+z+v+q+u ∧ v ≤ 2*0.052/l ∧
      x^2 ≤ (∫ t in Ioi (1600:ℝ), f t) ∧ y^2 ≤ (∫ t in Ioi (1600:ℝ), g t) ∧
      z^2 ≤ (∫ t in Ioi (1600:ℝ), h t) ∧ q^2 ≤ (∫ t in Ioi (1600:ℝ), a t) ∧
      IntegrableOn (fun t => b t ^ 2) (Ioi (1600:ℝ)) ∧
      (∫ t in Ioi (1600:ℝ), b t ^ 2) ≤ 1/l^2 ∧
      (∀ t ∈ Ioi (1600:ℝ),
        let V := (∫ y : ℝ, (1/(1+(y*t/6)^2))^2) / (2*π)
        let W := (∫ y : ℝ, (2/y * deriv (fun s : ℝ => 1/(1+(y*s/6)^2)) t)^2) / (2*π)
        let X := (∫ y : ℝ, (2/y * (1-1/(1+(y*t/6)^2)))^2) / (2*π)
        (0 ≤ f t ∧ f t ≤ (1.62*R)^2 / √t * V) ∧
        (0 ≤ g t ∧ g t ≤ (1.62*R)^2 / √t * W) ∧
        (0 ≤ h t ∧ h t ≤ (1.6*R)^2 / (t^2*√t) * X) ∧
        (0 ≤ a t ∧ a t ≤ 4.4^2 / (t*√t) * b t ^ 2 * X)) ∧
      u^2 ≤ ((∫ y in Ioc (0:ℝ) (6/1600), j y) +
        (∫ y in Ioc (6/1600:ℝ) 1, j y)) / π + (0.052*R)^2 ∧
      (∀ y ∈ Ioc (0:ℝ) 1, 0 ≤ j y ∧ j y ≤ (1.62*R)^2/40 *
        ((1-1/(1+(y/(6/1600))^2))^2 * ((∫ x : ℝ, (2*y/(x^2+y^2))^2)/(2*π))))) :
    J ≤ 1.62*R*√(6/80)*(1+√2/6) +
          1.6*R*√(2/(40*6)) + 2*0.052/l + 4.4*√(1/(40*6))/l +
          R * √(1.62^2 * (0.25+Real.log (1600/6)) / (π*40) + 0.052^2) := by
  obtain ⟨x,y,z,v,q,u,f,g,h,a,b,j,hJ,hv,hx,hy,hz,hq,hi,hb,ht,hu,hj⟩ := parts
  have bounds (t : ℝ) (ht' : t ∈ Ioi (1600:ℝ)) := by
    have h₀ : 0 < t := lt_trans (by norm_num) ht'
    obtain ⟨h₁,h₂,h₃⟩ := inc_cut_values t h₀
    have hh := ht t ht'
    dsimp only at hh
    rw [h₁,h₂,h₃,← mul_div_assoc _ _ (6^2),← mul_assoc,← mul_assoc] at hh
    exact hh
  obtain ⟨h₁,h₂,h₃⟩ := inc_long_price R x y z hr f g h hx hy hz
    (fun t ht => (bounds t ht).1) (fun t ht => (bounds t ht).2.1)
    (fun t ht => (bounds t ht).2.2.1)
  have h₄ := inc_product_price l q hl a b hq (fun t ht => (bounds t ht).2.2.2) hi hb
  have h₅ := inc_jump_price R u hr j hu (by
    intro s hs
    have hh := hj s hs
    rw [inc_jump_symbol s hs.1.ne', abs_of_pos hs.1, ← div_eq_mul_one_div] at hh
    exact hh)
  refine hJ.trans (add_le_add (add_le_add (add_le_add (add_le_add ?_ h₃) hv) h₄) h₅)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

#print axioms inc_fourier_price
end Karman.Wake
