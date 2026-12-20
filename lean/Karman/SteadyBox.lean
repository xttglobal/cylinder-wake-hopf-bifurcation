import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Steady iteration on the closed parameter interval

The A9 box and prices are from `notes/coupling/tools/split_I.txt`, with the
feedback and five observation bounds enlarged as in `notes/assembly.md`, A13.
The arithmetic follows `notes/coupling/tools/close_split.py`. This checks the
consequences of the stated prices, independently of their analytic derivation.
-/

namespace Karman.Wake

namespace Box

-- Box radii, symmetric and full inverse bounds, and residual data.
def X : ℚ := 0.0000000133
def M : ℚ := 0.00000087
def bs : ℚ := 2.06
def b : ℚ := 2.4
def m : ℚ := 0.00000001
def ma : ℚ := 0.00000000235
def rho : ℚ := 0.000000000616
def rhoW : ℚ := 0.00000000426

-- Far feedback and observation bounds on the closed interval.
def q : ℚ := 0.770000001
def kappaA : ℚ := 0.0044
def D : ℚ := 24.250001
def D1 : ℚ := 0.030001
def D0 : ℚ := 0.900001
def D4 : ℚ := 805.600001
def DR : ℚ := 0.180001

-- Source, lift and energy constants.
def Ts : ℚ := 0.00571
def T : ℚ := 0.00794
def T0 : ℚ := 0.06252
def tP : ℚ := 0.00085
def t0 : ℚ := 0.02842
def lam : ℚ := 23.49
def C4 : ℚ := 1.631
def R1 : ℚ := 1600

-- Image of the box for symmetric data.
def H : ℚ := lam * C4 ^ 2 * R1
def K : ℚ := lam * C4 * 40 * D4
def slope : ℚ := 2 * M / kappaA
def C : ℚ := 1 / (1 - q * (1 + slope))
def P : ℚ := M + m
def A : ℚ := C * (ma + M * M / kappaA)
def E : ℚ := X + tP * P + t0 * A
def B : ℚ := Ts * P + T0 * A + rho + H * E ^ 2
def X1 : ℚ := bs * B
def M1 : ℚ := C * (D * B + D1 * P + D0 * A + q * m + DR * rhoW + K * E ^ 2)

-- Differences use the full T and b, with the symmetric energy E.
def e : ℚ := tP + t0 * C * slope
def u : ℚ := 2 * H * E
def v : ℚ := T + T0 * C * slope + u * e
def j11 : ℚ := b * u
def j12 : ℚ := b * v
def j21 : ℚ := C * (D * u + 2 * K * E)
def j22 : ℚ := C * (D * v + D1 + D0 * C * slope + 2 * K * E * e)

end Box

noncomputable section

def boxX : ℝ := Box.X1
def boxM : ℝ := Box.M1
def innerE : ℝ := Box.E
def Jxx : ℝ := Box.j11
def Jxm : ℝ := Box.j12
def Jmx : ℝ := Box.j21
def Jmm : ℝ := Box.j22
def theta : ℝ := Box.slope

theorem steady_box :
    boxX ≤ 0.0000000133 ∧ boxM ≤ 0.00000087 ∧ innerE < 0.00000001437 ∧
    Jxx ≤ 0.006892 ∧ Jxm ≤ 0.019321 ∧ Jmx ≤ 0.457515 ∧ Jmm ≤ 0.987395 ∧
    0 < 1 - 0.770000001 * (1 + theta) ∧ 2 * (0.00000087 : ℝ) * 937.5 < 0.02 := by
  simp only [boxX, boxM, innerE, Jxx, Jxm, Jmx, Jmm, theta,
    ← Rat.cast_ofScientific (K := ℝ), ← Rat.cast_one (α := ℝ), ← Rat.cast_ofNat (α := ℝ) 2,
    ← Rat.cast_add (α := ℝ), ← Rat.cast_mul (α := ℝ), ← Rat.cast_sub (α := ℝ),
    Rat.cast_le, Rat.cast_lt, Rat.cast_pos]
  decide +kernel

#print axioms steady_box

end

end Karman.Wake
