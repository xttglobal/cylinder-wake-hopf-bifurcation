import Karman.MeanMap

namespace Karman.Wake

/-- Substituting the upper bounds for the intermediate errors gives
the two coupled inequalities for the mean map. -/
theorem mean_prices {m ma ρ rw oc n E M P A B : ℝ}
    (hp : P ≤ M + m)
    (ha : A ≤ 1 / (1 - 0.77 * (1 + 0.000142)) * (ma + 0.000142*M))
    (hb : B ≤ 0.00169*P + 0.06252*A + ρ + 2*23.49*1.631^2*1600*0.0000000042*(E+n))
    (he : E ≤ 2*B + 0.00085*P + 0.02842*A)
    (hm : M ≤ 1 / (1 - 0.77 * (1 + 0.000142)) * (24.25*B + 0.03*P + 0.9*A +
        0.77*ma + 0.18*rw + oc + 2*23.49*1.631*40*805.6*0.0000000042*(E+n))) :
    E ≤ (meanMap m ma ρ rw oc n E M).1 ∧ M ≤ (meanMap m ma ρ rw oc n E M).2 := by
  norm_num [meanMap] at ha hb he hm ⊢
  constructor
  · linarith only [hp, ha, hb, he]
  · linarith only [hp, ha, hb, hm]

#print axioms mean_prices

end Karman.Wake
