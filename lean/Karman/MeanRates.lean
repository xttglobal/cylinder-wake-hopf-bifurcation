import Karman.MeanRotate
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity

namespace Karman.Wake

noncomputable section

/-- The rounding convention of oscillation/tools/patchbound.py:24, on positive rationals. -/
def meanRound (x : ℝ) : ℝ := (1 + (Nat.sqrt ⌊x * 10^60⌋₊ : ℝ)) / 10^30

def meanC : ℝ := meanRound (meanRound (1 / (12.56 * 0.186^2)))
def meanZ : ℝ := 8*0.00003157*meanRound (1/(1600*0.004))
def meanP : ℝ := meanRound (64*0.00000351*meanRound (1/(0.003*0.004))/1600*0.00000351)

/-- The two affine combinations in oscillation/tools/tight.py:116–124. -/
def meanH : ℝ := 0.15*(6.038e-7+3.470e-7)+(1-0.15)*(1.195e-7+2.342e-7)
def meanE : ℝ := 0.15*(9.643e-7+9.311e-7)+(1-0.15)*(2.169e-7+6.297e-7)

/-- mp includes the exterior charge. mz combines the dual mass and curl charges
by the outward square root in meanoutput.py:36. -/
def meanTrialRate (mp mz : ℝ) : ℝ :=
  0.04793*meanH+0.001*((0.00003467+0.000005893)*0.00000580/0.186+
    (0.00002262+0.000006412)*0.00000351)+(0.000005893*mz+0.000006412*mp)+
    0.00003467*0.00002262*(meanC*0.04793+0.001/0.186)

def meanInnerRate : ℝ :=
  meanE+0.000005893*(0.470+meanC*0.1982)+0.000006412*1.729+12*0.00003467*0.00002262

def meanOuterRate : ℝ :=
  2*2.32*0.00003157*0.000005893+0.00003467*0.00000580/0.186+
    0.00002262*0.00000351+0.00003467*0.00002262/0.186

def meanPlaneRate : ℝ :=
  1000000*1.006057*(2*2.32^2*meanZ*0.000005893+
    (meanC*meanC*(0.00003467*0.00000580+0.00003467*0.00002262)+meanC*meanP*0.00002262))

theorem mean_rates : 0 ≤ meanInnerRate ∧ 0 ≤ meanOuterRate ∧ 0 ≤ meanPlaneRate := by
  have round (x : ℝ) : 0 ≤ meanRound x := by unfold meanRound; positivity
  have hC : 0 ≤ meanC := round _
  have hP : 0 ≤ meanP := round _
  have hZ : 0 ≤ meanZ := mul_nonneg (by norm_num) (round _)
  have hE : 0 ≤ meanE := by norm_num [meanE]
  unfold meanInnerRate meanOuterRate meanPlaneRate
  exact ⟨by positivity, by positivity, by positivity⟩

#print axioms mean_rates
end
end Karman.Wake
