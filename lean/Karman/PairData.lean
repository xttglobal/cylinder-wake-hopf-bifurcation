import Karman.PairMono

/-! # Quantities in the phase and compressed-trial tests
The archive and the stored complex numbers are defined in JetData.
The six compression numerators are the nano table of
`../karmanhopf/certificates/mode.txt`. Units are 10⁻⁹.
The sums below use the direct array P throughout, including (0,2) and (2,0)
in the polynomial. The discarded magnitude is precisely the amount removed
from the error estimate in `../karmanhopf/tools/pairing.py`, lines 34–42.
-/
noncomputable section
namespace Karman.Wake
open JetData

def pairS : ℝ := scaled 23.46396844
def pairDelta : ℝ := max (23.46396844 - 23.463916) (23.464021 - 23.46396844) / H0
def pairD : ℂ := ⟨0.01336003, 0.00066265⟩

def pairN (i j : ℕ) := (degree i).1 + (degree j).1
def pairK (i j : ℕ) := (degree i).2 + (degree j).2

def pairModel (s t : ℂ) : ℂ :=
  ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
    pairing 0 i j * s ^ pairN i j * t ^ pairK i j

def pairSlope : ℂ :=
  ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
    if pairK i j = 1 then pairing 0 i j * (pairS:ℂ) ^ pairN i j else 0

def pairVariation : ℝ :=
  ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
    modulus (pairing 0 i j) * pairVar 0.028 0.00402 pairDelta (pairN i j) (pairK i j)

def pairDiscard : ℝ :=
  ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
    (if (i,j) = (0,2) ∨ (i,j) = (2,0) then 0 else modulus (pairing 0 i j)) *
      (0.028:ℝ) ^ pairN i j

def pairError : ℝ := jetRatio 0.028 1 * 0.0000167 - pairDiscard

def pairRadius : ℝ :=
  ((⌊10 ^ 25 * ‖pairSlope / T0 - pairD‖⌋ : ℝ) + 1) / 10 ^ 25 +
    (pairVariation + pairError / (1 - 0.00402)) / T0

def pairCost (k j : ℕ) : ℝ := up * (vv k j + dv k j)

def pairComp (k : ℕ) : ℝ :=
  if k = 0 then 28708/10^9 + 20973/10^9 * |pairS| + 12957/10^9 * |pairS|^2
  else 29170/10^9 + 21571/10^9 * |pairS| + 14806/10^9 * |pairS|^2

def pairTr (k : ℕ) : ℝ :=
  0.00402 * (pairCost k 2 + 0.028 * pairCost k 4 + 0.00402 * pairCost k 5)

def pairMove (k : ℕ) : ℝ :=
  pairDelta * (pairCost k 1 + 2 * 0.028 * pairCost k 3) + pairTr k + pairComp k

end Karman.Wake
