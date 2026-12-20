import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Agreement of the exterior rows with the lifted field -/

namespace Karman.Wake

/-- Once the two representations have the same inhomogeneous part, only the
linear feedback from the annulus survives subtraction. -/
theorem agree_data {E X : Type} [AddCommGroup E] [AddCommGroup X]
    (K : E →+ X) (r : X →+ E) (u v observed exterior near returning nonlinear : X)
    (hv : v = observed + near + returning - K (r v))
    (hu : u = observed + exterior - nonlinear - K (r u))
    (hnear : near + returning = exterior - nonlinear) :
    v - u = -K (r (v - u)) := by
  rw [map_sub, map_sub]
  conv_lhs => rw [hv, hu, add_assoc observed near returning, hnear]
  abel

/-- In the exterior the lift vanishes. In the representation for `c`, the
lifted datum for `y₁` supplies the inner part `Ki` of the annulus return.
The equation for `y₁` supplies the outer part `Ko`. The convolutions
of the force and quadratic term are split at `R₂` as `f₀, f₁` and `n₀, n₁`,
and `b₁` is the linear convolution of `u` beyond `R₂`. -/
theorem agree_incident {E X : Type} [AddCommGroup E] [AddCommGroup X]
    (K Ki Ko : E →+ X) (r : X →+ E) (u v c y₀ y₁ observed R f₀ f₁ n₀ n₁ b₁ : X)
    (hsplit : ∀ x, Ki x + Ko x = K x)
    (hv : v = c + y₀ + y₁)
    (hrep : c = observed - K (r c) - Ki (r y₁))
    (hy₀ : y₀ = -(f₀ + n₀ + K (r y₀)))
    (hy₁ : y₁ = -(f₁ + b₁ + n₁ + Ko (r y₁)))
    (hR : R = observed - (f₀ + f₁))
    (hup : u = R - (K (r u) + b₁ + (n₀ + n₁))) :
    v - u = -K (r (v - u)) := by
  apply agree_data K r u v observed (-(f₀ + f₁) - b₁) (-(f₀ + n₀))
    (-(f₁ + b₁ + n₁)) (n₀ + n₁)
  · rw [hv, map_add, map_add, map_add, map_add, ← hsplit (r y₁)]
    conv_lhs => rw [hy₁, hy₀, hrep]
    abel
  · conv_lhs => rw [hup, hR]
    abel
  · abel

/-- Restrict the homogeneous equation to the annulus, where the row bound
forces its solution to vanish. Substitution then gives agreement everywhere. -/
theorem agree_rows {E X : Type} [NormedAddCommGroup E] (L : E → E) (K : E → X)
    (r : X → E) (v u : X) [AddCommGroup X]
    (he : v - u = -K (r (v - u))) (hr : ∀ x, r (-K x) = -(L x))
    (hz : K 0 = 0) (hb : ∀ x, ‖L x‖ ≤ 0.770000001 * ‖x‖) : v = u := by
  have hfix : r (v - u) = -(L (r (v - u))) := (congrArg r he).trans (hr _)
  have hn : ‖r (v - u)‖ = ‖L (r (v - u))‖ :=
    (congrArg (fun x : E => ‖x‖) hfix).trans (norm_neg _)
  have hzero : r (v - u) = 0 := by
    apply norm_eq_zero.mp
    linarith only [hn, hb (r (v - u)), norm_nonneg (r (v - u))]
  apply sub_eq_zero.mp
  rw [he, hzero, hz, neg_zero]

#print axioms agree_data
#print axioms agree_incident
#print axioms agree_rows

end Karman.Wake
