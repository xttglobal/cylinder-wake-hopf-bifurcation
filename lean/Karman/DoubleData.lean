import Karman.DoubleWindow
import Karman.PairNorm

/-! The scalar arguments of doublecheck.py:222–275. The values n,e,mass
and inn are taken after positive(), before any of the remaining arithmetic.
The first slot of np.vdot is the second index of a recorded pair. -/
namespace Karman.Wake
noncomputable section

structure DoubleData where
  n : Fin 10 → ℝ
  e : Fin 10 → ℝ
  mass : Fin 2 → ℝ
  inn : Fin 3 → ℝ
  J : Fin 8 → ℂ

namespace DoubleData
def a (D : DoubleData) (i : Fin 10) := D.n i + D.e i
def mh (D : DoubleData) := (D.mass 0 + D.e 0) / 0.373
def md (D : DoubleData) := (D.mass 1 + D.e 1) / 0.373
def G₁ : ℝ := 23.49 * 1.437e-8
def G₂ : ℝ := 1.0011 * 0.000025 * (0.028 * H0 / 0.04)^2
def ph (D : DoubleData) := 2*doubleDW*D.mh/0.373 + G₁*D.inn 0 + G₂*D.mh
def pd (D : DoubleData) := (2*doubleDW*D.md + G₁*D.inn 1 + G₂*D.a 1)/0.373
def pc (D : DoubleData) := 2*doubleDW*D.mh*D.md + G₁*D.inn 2 + G₂*D.mh*D.a 1
def rh (D : DoubleData) := D.a 4 + doubleDL*D.a 5 + doubleDL^2*D.a 6 + D.ph
def rd (D : DoubleData) := D.a 7 + doubleDL*D.a 8 + doubleDL^2*D.a 9 + D.pd
def charge (D : DoubleData) (i j : Fin 10) := 1.0000001 *
  (D.n i*D.e j + D.e i*(D.n j + D.e j) + 1e-8*D.n i*D.n j) + 1e-120
def center (D : DoubleData) := D.J 0 + D.J 2
def rad (D : DoubleData) := D.charge 0 3 + D.charge 4 1 +
  doubleDL * (pairNorm (D.J 3) + D.charge 5 1) +
  doubleDL^2 * (pairNorm (D.J 4) + D.charge 6 1) + D.pc
end DoubleData
end
end Karman.Wake
