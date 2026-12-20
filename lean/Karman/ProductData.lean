import Karman.OverlapPrice

/-! # The eight product moments of the verified record

`proof/fixed.txt:19` of `../karman/rigour/certificates/oscillation` (karman fb00dd7, PINS c7fa278c…, row R6) prints
the eight moments of `proof/modes.py:136–139` as binary64 numbers rounded upwards (`common.up`). `overlap.bound`
(`tools/overlap.py:74`) then inflates each by `patchbound.up`, x ↦ x·1.0000001 + 10⁻¹²⁰. `Products` holds the
inflated values (`OverlapPrice.lean`), so `verifiedProducts` applies the same inflation to the exact binary64
values. The record's own comparison is `radius < 1.16097e-7` (`modes.py:143–144`, `fixed.txt:33`). -/

namespace Karman.Wake
noncomputable section

/-- `patchbound.up`. -/
def boundUp (x : ℝ) : ℝ := x * 1.0000001 + 1 / 10 ^ 120

def verifiedProducts : Products where
  pp := boundUp (5621350380438057 / 72057594037927936)
  zz := boundUp (5660876741773267 / 144115188075855872)
  hh := boundUp (6529554028872623 / 147573952589676412928)
  hp := boundUp (8168128396063253 / 4611686018427387904)
  hz := boundUp (2924218250380195 / 590295810358705651712)
  kz := boundUp (2832458544871945 / 295147905179352825856)
  pd := boundUp (8270071897814947 / 2361183241434822606848)
  ld := boundUp (8444259221801333 / 2361183241434822606848)

end
end Karman.Wake
