import Karman.PairMass
import Karman.PairPrice
import Karman.PairSum

namespace Karman.Wake

/-- Transfer the pairing polynomial's slope bound to the phase pairing at the crossing. -/
theorem pair_phase {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : StreamPencil E)
    (ι : E →ₗ[ℂ] H) (t : ℂ) (s : ℂ)
    (hM : ∀ x y, inner ℂ y (A.M x) = (T0 : ℂ) * inner ℂ (ι y) (ι x))
    (hd : deriv A.scalar t = inner ℂ (A.dual (star t)) (A.M (A.primal t)))
    (hj : DifferentiableOn ℂ A.scalar (Metric.closedBall 0 1)) (ht : ‖t‖ < 0.00402)
    (hs : ‖s‖ ≤ 0.028) (h₀ : ‖(pairS : ℂ)‖ ≤ 0.028)
    (hδ : ‖s - (pairS : ℂ)‖ ≤ pairDelta)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖A.scalar z / T0 - pairModel s z / T0‖ ≤ pairError / T0)
    (hc : pairRadius < 0.000078) :
    ‖inner ℂ (ι (A.dual (star t))) (ι (A.primal t)) -
      (⟨0.01336003,0.00066265⟩ : ℂ)‖ ≤ 0.000078 := by
  have hB := pair_diff s
  exact pair_mass A ι t (fun z => pairModel s z / T0) (pairError / T0) hM hd hj ht
    (hB.differentiableOn.div_const (T0 : ℂ)) he
    (pair_price s t hB (pair_sum s t hs h₀ ht.le hδ) hc)

#print axioms pair_phase

end Karman.Wake
