import Karman.IncInput
import Karman.SignedSteady
import Karman.SteadyCoord

namespace Karman.Wake

open Incident

/-- Unscaled entries of a single real or imaginary phase. The first five
entries are val, err, trial, dual(h, True), L4h from meanscalar.solve.
The last four are the two nine-row columns b[:9,6:8] and the exterior
entries b[9][0], b[9][2] used in incscalar.price. -/
structure PhasePrices where
  mid : ℝ
  rad : ℝ
  trial : ℝ
  dual : ℝ
  fourth : ℝ
  product : Fin 9 → ℝ
  strain : Fin 9 → ℝ
  tailMass : ℝ
  tailSup : ℝ

/-- Direct stress term in ../karmannear/tools/incscalar.py:124–128. -/
noncomputable def PhasePrices.fixed (p : PhasePrices) : ℝ :=
  23.49/2*(incRoot (∑ j, (p.product j)^2)*incD +
    incRoot (∑ j, (p.strain j)^2)*incD4*incD4/2 +
    0.01/1600*(p.tailMass*incD+incD*incD/2))

/-- Exterior output and transport, ../karmannear/tools/incscalar.py:132–135.
The routine incident returns the upper endpoints, including in the trace term. -/
noncomputable def PhasePrices.incident (p : PhasePrices) : ℝ :=
  2*p.tailSup*(5.8e-6*2.5e-7+0.00003157*incRoot (2*2.5e-7*3.2e-7))+
    23.49*0.053*(0.01*2.5e-7+2*0.00001*101*incRoot (2*2.5e-7*3.2e-7))

/-- Ring comparison in ../karmannear/tools/meanscalar.py:127–138.
The quantities n,m are nc and L4m. -/
noncomputable def signedPrice (p : PhasePrices) (n m tr e c : ℝ) : ℝ :=
  |p.mid-c|+p.rad+p.trial+p.dual*0.019+signedRate n m p.fourth+
    ((tr+3.01e-12)*(1.85+0.01330)+e)

/-- Tight comparison in ../karmannear/tools/incscalar.py:124–151.
d and tr are the program's inputs, with their physical bounds stated separately. -/
noncomputable def changedPrice (p : PhasePrices) (d tr : ℝ) : ℝ :=
  (p.fixed+d*0.0026+changedRate*0.0026+(tr+3.01e-12)*0.44+p.incident+1e-15)*1000000

/-- Trial gradient charge after adding the collar (meanscalar.py:111–112). -/
noncomputable def meanTrialGrad (n : ℝ) : ℝ :=
  incRoot (n^2+6.284*1600*0.00036*0.00006)
end Karman.Wake
