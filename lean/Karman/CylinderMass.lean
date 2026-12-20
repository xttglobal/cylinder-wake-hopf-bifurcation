import Karman.MassPair
import Karman.MassTensor
import Karman.ModeMass
import Karman.BinderType

/-! # The reference mass at row zero of inverse.mass

The four channels are the two derivatives of the real and imaginary
parts. Each cell has eight local shapes along each axis. Width and slope
factors are included in the coordinate polynomials. -/

namespace Karman.Wake
open MeasureTheory
noncomputable section

abbrev MassCell := Fin 4 × Fin 536 × Fin 49

def massContribution (P Q : MassCell → Fin 64 → Polynomial ℝ) (a : MassCell → Fin 64 → ℝ)
    (r : MassCell × Fin 64 × Fin 64) : ℝ :=
  let (c,i,j) := r
  a c i * a c j * massMoment (P c i) (P c j) * massMoment (Q c i) (Q c j)

/-- Separate the finite element identity and local floating factors from the
strict comparison on the two computed sums. In the absolute sum the absolute
value is taken before adding contributions of adjacent cells. -/
theorem cylinder_mass {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : StreamPencil E) (v : E) (val total : ℝ)
    (data : ∃ (P Q : MassCell → Fin 64 → Polynomial ℝ) (a : MassCell → Fin 64 → ℝ),
      (∀ c i, (P c i).degree < 18) ∧ (∀ c i, (Q c i).degree < 18) ∧
      (modeD A v v).re = (∑ c, ∫ t in Set.Icc (0:ℝ) 1, ∫ u in Set.Icc (0:ℝ) 1,
        (∑ i, a c i * (P c i).eval t * (Q c i).eval u)^2) ∧
      (binder_type% data in (mass_pair (massContribution P Q a) val total))) :
    ∀ B : StreamPencil E, A.M = B.M → |modeNorm B v ^ 2 - val| ≤ 0.00000001 * total := by
  obtain ⟨P,Q,a,hp,hq,hm,hr⟩ := data
  have hn : 0 ≤ (modeD A v v).re := by
    rw [hm]
    exact Finset.sum_nonneg (fun c _ => integral_nonneg (fun _ =>
      integral_nonneg (fun _ => sq_nonneg _)))
  intro B hb
  have he : modeD B v v = modeD A v v := by unfold modeD; rw [hb]
  rw [modeNorm, he, Real.sq_sqrt hn, hm]
  have ht := mass_pair (massContribution P Q a) val total hr
  rw [Fintype.sum_prod_type] at ht
  refine Eq.trans_le (congrArg (fun r : ℝ => |r - val|) ?_) ht
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]
  exact mass_tensor (P c) (Q c) (a c) (hp c) (hq c)

#print axioms cylinder_mass
end
end Karman.Wake
