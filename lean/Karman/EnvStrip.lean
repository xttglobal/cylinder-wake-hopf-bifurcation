import Karman.BaseFlow
import Karman.Localization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The signed envelope on the spline: the (b) premise of `envelope.cpp` (draft statement)

`notes/lean/envelope-plan.md`, pieces 2–3. `../karman` at 26d4411, `rigour/verified/base/envelope.cpp` (run as
`bash verified/base/envelope.sh 111 174`, job 6b743ad4, record `verified/base/repaired/envelope.log`: maximum ratio
.987321449087, "FINITE ENVELOPE PASS before blending"), `notes/rigour/base.md` "Signed envelope on the spline".

* `polarW ξ θ`: the five polar entries of `geom` (envelope.cpp l. 48–55) for P = `Base.interior LC`, the stored spline
  stream with (1 + 2ξ)e^{−ξ} sin θ already subtracted (so the program's M, X corrections are inside P): with
  t = P_θ, x = P_ξ, a = P_ξθ − P_θ, b = P_ξξ − P_ξ, d = P_θθ + P_ξ, s = sin θ, c = cos θ,
  (ct + sx, st − cx, (c² − s²)a + sc(b − d), 2sca + s²b + c²d, 2sca − c²b − s²d), in units r, r, r², r², r².
* `colE ξ θ`: the program's elementary column at λ = λ_c (envelope.cpp l. 72–80): T = λr/2, τ = 1/T,
  h = T(1 − c), a = e^{−h}√(π/λ) r^{−1/2}, k̃₀ = a(1 − τ/8 + 9τ²/128), k̃₁ = a(1 + 3τ/8 − 15τ²/128),
  d̃q = a(τ/2 − 24τ²/128), D = k̃₁ − τ, R = r/(4π). No Bessel function enters: this is the centre of the program's
  enclosure of the Oseen column.
* `EnvelopeStripCertified`: the four tests (l. 94–97) in pointwise form (the cell's lower values r_l, g_lo and upper
  r_h replaced by r, g, r, which only weakens them), F = `Base.flux LC` (the program's `F`, base.cpp l. 14, the first
  spline column), on ξ ∈ [bx 111, bx 174], θ ∈ [0, π].

Key: program `rigour/verified/base/envelope.cpp` (PINS.sha256 54016a61…), command
`bash verified/base/envelope.sh 111 174 >verified/base/repaired/envelope.log` (verified/README.md, base block), record
`verified/base/repaired/envelope.log`, sha256 284488a383548c3d5fa7fcd8fce6dcaa6a34250aa119ad9173783977a76ba0fd
(= PINS.sha256 l. 882), cq job 6b743ad4.

Why the pointwise form follows from what the program asserts: the program's λ runs over a disc about 23.465 that holds
λ_c; `glow` uses vmin = 23.44 ≤ λ_c (far.hpp l. 5) and the cell's lower r and θ, so g_lo ≤ g; b_k uses the strip's lower
r and r/(1+r) increases; 1/r_h ≤ 1/r; and `bound` encloses every member of the enclosure, the centre (the elementary
column, without the Bessel truncation radius of `approx`) included. The derivatives are those of Lean's `fderiv`, so the
statement is guarded by C² at the point (as `ChartRestCertified` guards by differentiability).

Status: a statement, keyed (b). Not yet used by any theorem. On bx 111 ≤ ξ ≤ bx 167 (r up to 1.80·10⁵) `Base.matched`
is `interior`, so there it speaks of Lean's field; on strips 167–173 it is the spline before blending, and the blend
region needs blend.cpp as well.
-/

noncomputable section
namespace Karman.Wake.EnvStrip
open Real

/-- The interior stream at λ_c as a function of (ξ, θ). -/
def Pin (q : ℝ × ℝ) : ℝ := Base.interior LC q.1 q.2

/-- First partial derivative of `Pin` in direction v. -/
def d1 (q v : ℝ × ℝ) : ℝ := fderiv ℝ Pin q v

/-- Second partial derivative: ∂_w ∂_v `Pin`. -/
def d2 (q v w : ℝ × ℝ) : ℝ := fderiv ℝ (fun p => fderiv ℝ Pin p v) q w

/-- The five polar entries of `geom`. -/
def polarW (ξ θ : ℝ) : Fin 5 → ℝ :=
  let q : ℝ × ℝ := (ξ, θ)
  let s := Real.sin θ
  let c := Real.cos θ
  let t := d1 q (0, 1)
  let x := d1 q (1, 0)
  let a := d2 q (1, 0) (0, 1) - t
  let b := d2 q (1, 0) (1, 0) - x
  let d := d2 q (0, 1) (0, 1) + x
  ![c * t + s * x, s * t - c * x, (c ^ 2 - s ^ 2) * a + s * c * (b - d),
    2 * s * c * a + s ^ 2 * b + c ^ 2 * d, 2 * s * c * a - c ^ 2 * b - s ^ 2 * d]

/-- The program's elementary column at λ = λ_c. -/
def colE (ξ θ : ℝ) : Fin 5 → ℝ :=
  let r := Real.exp ξ
  let s := Real.sin θ
  let c := Real.cos θ
  let T := LC * r / 2
  let τ := 1 / T
  let h := T * (1 - c)
  let a := Real.exp (-h) * Real.sqrt (π / LC) / Real.sqrt r
  let k₀ := a * (1 - τ / 8 + 9 * τ ^ 2 / 128)
  let k₁ := a * (1 + 3 * τ / 8 - 15 * τ ^ 2 / 128)
  let dq := a * (τ / 2 - 24 * τ ^ 2 / 128)
  let D := k₁ - τ
  let R := r / (4 * π)
  ![R * (k₀ + c * D), R * s * D, R * (T * (k₀ * s ^ 2) + (1 - 2 * c ^ 2) * D),
    -(R * s) * (T * (k₁ + c * k₀) + 2 * c * D), -(R * s) * (T * ((c - 1) * k₀ - dq) + 2 * c * D)]

/-- The four constants 1.1·F_max²·kw[k]/10⁶ (`far.hpp` l. 3–6, F_max = 33.1, kw = 2836, 545, 4296, 27554). -/
def ec (k : Fin 4) : ℝ := 11 / 10 * (331 / 10) ^ 2 * ![2836, 545, 4296, 27554] k / 1000000

/-- **The signed envelope on the spline** ((b): envelope.cpp's four tests, pointwise form, at λ = λ_c). -/
def EnvelopeStripCertified : Prop :=
  ∀ ξ θ : ℝ, Base.bx 111 ≤ ξ → ξ ≤ Base.bx 174 → 0 ≤ θ → θ ≤ π → ContDiffAt ℝ 2 Pin (ξ, θ) →
    let r := Real.exp ξ
    let g := 1 + LC * r * (1 - Real.cos θ)
    let v : Fin 5 → ℝ := fun i => polarW ξ θ i - Base.flux LC * colE ξ θ i
    |v 0| * Real.sqrt g ≤ ec 0 * Real.sqrt (r / (1 + r)) + 7 * Real.sqrt g / r ∧
    |v 1| * Real.sqrt r ≤ ec 1 * (r / (1 + r)) + 7 / Real.sqrt r ∧
    Real.sqrt (v 2 ^ 2 + v 4 ^ 2) * Real.sqrt g ≤ ec 2 * Real.sqrt (r / (1 + r)) ^ 3 + 14 * Real.sqrt g / r ∧
    |v 3| * g / Real.sqrt r ≤ ec 3 * (r / (1 + r)) + 14 * g / (r * Real.sqrt r)

end Karman.Wake.EnvStrip
