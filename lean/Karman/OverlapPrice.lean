import Karman.RoundRoot
import Karman.FourthMass
import Karman.SecondLinear
import Mathlib.Tactic.GCongr

/-! The eight arguments are the inflated product norms, after `up` in
`oscillation/tools/overlap.py`. In particular pp and zz bound **squares**
of fourth norms. The square roots are rounded after each operation. -/

namespace Karman.Wake
noncomputable section

/-- Values in the order returned by `overlap.products` and inflated in `bound`. -/
structure Products where
  pp : ℝ
  zz : ℝ
  hh : ℝ
  hp : ℝ
  hz : ℝ
  kz : ℝ
  pd : ℝ
  ld : ℝ

namespace Products

def W : ℝ := 23.464021 / 4
def a : ℝ := 0.00003467
def b : ℝ := 0.00002262
def c₄ (k : ℝ) : ℝ := roundRoot (roundRoot (1 / (12.56 * k^2)))

def R (m : Products) : ℝ :=
  W * roundRoot 2 * (roundRoot m.pp + c₄ 0.186 * a / 2) * c₄ 0.186 * a

def S (m : Products) : ℝ :=
  (c₄ 0.186 + c₄ 0.373) * roundRoot m.zz * a +
    roundRoot 2 * (roundRoot m.pp + c₄ 0.186 * a) * c₄ 0.373 * b

def first (m : Products) : ℝ :=
  W * a * roundRoot (m.pd^2 + (m.ld/0.186)^2) + roundRoot 2 * m.hp * b +
    a * roundRoot (m.hz^2 + (m.kz/0.186)^2)

def second (m : Products) : ℝ :=
  W / 2 * roundRoot 2 * (c₄ 0.186 * a)^2 * 0.001249 +
    roundRoot 2 * roundRoot m.hh * c₄ 0.186 * a * b

/-- `oscillation/tools/overlap.py:73–91` with the inputs in `tight.py:16`. -/
def radius (m : Products) : ℝ :=
  3.922 / 10^9 + m.first + m.second +
    (1.0011 / 0.0733) * (m.R * (m.S + 0.000006472) + m.S * 0.00003613)

theorem root_nn (x : ℝ) : 0 ≤ roundRoot x :=
  (Real.sqrt_nonneg _).trans (sqrt_roundRoot x)

theorem c₄_nn (k : ℝ) : 0 ≤ c₄ k := root_nn _

theorem fourth {K V L F : ℝ} (hk : 0 < K) (hv : 0 ≤ V) (hf : 0 ≤ F)
    (hY : L^2 ≤ 1 / (2*Real.pi) * F^2)
    (hH : F^4 ≤ V^4 * (Real.pi / K^2)) :
    L ≤ c₄ K * V := by
  refine (fourth_mass hk hv hf hY hH).trans (mul_le_mul_of_nonneg_right ?_ hv)
  exact (sqrt_roundRoot _).trans (roundRoot_mono (sqrt_roundRoot _))

theorem first_le (m : Products) {u v r s : ℝ} (hm : 0 ≤ m.hp)
    (hu : u^2 + (0.186*v)^2 ≤ a^2) (hr : r^2 + (0.186*s)^2 ≤ a^2) :
    W * (m.pd*u + m.ld*v) + (m.hz*r + m.kz*s) + Real.sqrt 2*m.hp*b ≤ m.first := by
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have hw : 0 ≤ W := by norm_num [W]
  refine (second_linear ha hb hw hu hr).trans ?_
  unfold first
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (sqrt_roundRoot _) (mul_nonneg hw ha))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sqrt_roundRoot _) hm) hb))
    (mul_le_mul_of_nonneg_left (sqrt_roundRoot _) ha)

theorem second_le (m : Products) :
    W / 2 * Real.sqrt 2 * (c₄ 0.186*a)^2 * 0.001249 +
      Real.sqrt 2 * roundRoot m.hh * c₄ 0.186 * a * b ≤ m.second := by
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have hw : 0 ≤ W := by norm_num [W]
  have hh := root_nn m.hh
  have hc := c₄_nn 0.186
  unfold second
  have h := sqrt_roundRoot 2
  gcongr

#print axioms root_nn
#print axioms c₄_nn
#print axioms fourth
#print axioms first_le
#print axioms second_le
end Products
end
end Karman.Wake
