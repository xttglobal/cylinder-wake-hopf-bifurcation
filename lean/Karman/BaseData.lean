import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Karman.Sha256
import Karman.BaseKnotLit

/-!
# Velocity data from the common file C

`lean/tools/extract_base.py` selects the stream coefficients of
`karmanhopf/runs/match174c_st.npz`, archive SHA-256
`262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4`.
The four text files are part of the definition. There is no floating-point
arithmetic here. A word is a sign digit, three hex digits for the denominator
exponent, and sixteen for the absolute numerator. One ASCII space or LF
follows each word. Row indices use four hex digits and the same separators.
-/

noncomputable section
namespace Karman.Wake.Base

private def rows : String := include_str "data/baseRows.hex"
private def knots : String := include_str "data/baseKnots.hex"
private def splineWords : String := include_str "data/baseSpline.hex"
private def exteriorWords : String := include_str "data/baseExterior.hex"

-- The four files are pinned by their SHA-256 (`sha256sum lean/Karman/data/base*.hex`). These `#guard`s check
-- at elaboration, by compiled evaluation of `Karman.Sha256.hex`, that each string read above has that digest;
-- the kernel never reads the strings. Control: `controls/BaseDataDigestFail.lean`.
#guard Karman.Sha256.hex rows.toUTF8 =
  "b725d0479ee1cf11035907bfeea6050ca4ffd516c07c277fed6315fcf331f244"
#guard Karman.Sha256.hex knots.toUTF8 =
  "39574a78c7e1e69a00393a3485a17eba4ab04b181934e31a5cbde76f83a57d6d"
#guard Karman.Sha256.hex splineWords.toUTF8 =
  "5c4b9bf6c12165453225251e298f7195b2d1603c2356e23fd37db02da39b593f"
#guard Karman.Sha256.hex exteriorWords.toUTF8 =
  "afc675c8883d680da6dcdaffd8eff408a24bc9213cb8ba4579849dc9fb7d85ae"

private def digit (s : String) (i : ℕ) : ℕ :=
  if h : i < s.utf8ByteSize then
    let c := (s.getUTF8Byte ⟨i⟩ h).toNat
    if c ≤ 57 then c - 48 else c - 87
  else 0

private def readHex (s : String) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 16 * readHex s i n + digit s (i + n)

private def dyadic (s : String) (i : ℕ) : ℝ :=
  let p := 21 * i
  let value := (readHex s (p + 4) 16 : ℝ) / 2 ^ readHex s (p + 1) 3
  if digit s p = 0 then value else -value

/-- The value n / 2^e of a literal dyadic (n, e) of `BaseKnotLit`. -/
def dval (a : ℕ × ℕ) : ℝ := (a.1 : ℝ) / 2 ^ a.2

/-- The first 175 words of the knot file are the binary64 log-radius knots: the literal list `KnotLit.radial`,
checked against the pinned file below. -/
def bx (i : ℕ) : ℝ := if i < 175 then dval (KnotLit.radial.getD i (0, 0)) else dyadic knots i

-- One row for each radial B-spline i = 2, ..., 185. The first two have no
-- stream block. Each row gives a span count and offsets in the two tables.
private def rowField (i field : ℕ) : ℕ := readHex rows (15 * (i - 2) + 5 * field) 4

def spans (i : ℕ) : ℕ :=
  if 2 ≤ i ∧ i < 186 then (KnotLit.meshes.getD (i - 2) []).length - 1 else rowField i 0

/-- Angular knots in units of π/11. The ends of each mesh are 0 and 11. Rows 2–185, j ≤ spans: the literal mesh
`KnotLit.meshes`, checked against the pinned file below. -/
def angleKnot (i j : ℕ) : ℝ :=
  if 2 ≤ i ∧ i < 186 ∧ j ≤ spans i then dval ((KnotLit.meshes.getD (i - 2) []).getD j (0, 0))
  else dyadic knots (rowField i 1 + j)

/-- The word at index w of the knot file equals the literal dyadic a: sign digit 0 and equal values
(cross-multiplied; the literal is a reduced fraction, the word is not). Computable, for the guards. -/
private def wordIs (w : ℕ) (a : ℕ × ℕ) : Bool :=
  digit knots (21 * w) == 0 &&
    readHex knots (21 * w + 4) 16 * 2 ^ a.2 == a.1 * 2 ^ readHex knots (21 * w + 1) 3

-- The literal knot tables are the words of the pinned files (compiled evaluation at elaboration; the kernel never
-- reads the strings). Control: `controls/BaseKnotLitFail.lean`.
#guard KnotLit.radial.length == 175 &&
  (List.range 175).all fun i => wordIs i (KnotLit.radial.getD i (0, 0))
#guard KnotLit.meshes.size == 184 &&
  (List.range 184).all fun k =>
    let l := KnotLit.meshes.getD k []
    rowField (k + 2) 0 + 1 == l.length &&
      (List.range l.length).all fun j => wordIs (rowField (k + 2) 1 + j) (l.getD j (0, 0))

/-- Exact binary64 centre `lam = lc` and x87 width `wakestore.H`. -/
def center : ℝ := 6604810328515543 / 2 ^ 48
def width : ℝ := 3689348816217649849 / 2 ^ 67

-- The spline table is transposed so the six raw powers of h are consecutive.
private def series (l : ℝ) (col : ℕ) : ℝ :=
  ∑ k ∈ Finset.range 6, dyadic splineWords (6 * col + k) * (l - center) ^ k

/-- The first of the five global columns in C. -/
def flux (l : ℝ) : ℝ := series l 0

def folded (l : ℝ) (i j : ℕ) : ℝ := series l (rowField i 2 + j)

-- In contrast, the exterior table contains seven powers of u = h/H.
private def exteriorSeries (l : ℝ) (col : ℕ) : ℝ :=
  ∑ k ∈ Finset.range 7, dyadic exteriorWords (7 * col + k) * ((l - center) / width) ^ k

/-- The Hermite slope for the exceptional profile (2,1). -/
def slope (l : ℝ) : ℝ := exteriorSeries l 0

-- Lexicographic order (j,k) for 2 ≤ j ≤ 6 and 0 ≤ k ≤ floor(j/2).
-- The number of previous pairs is (j-2) + sum_{m=1}^{j-1} floor(m/2).
private def pairIndex (j k : ℕ) : ℕ := j - 2 + (j - 1) ^ 2 / 4 + k

def potential (l : ℝ) (j k : ℕ) : ℝ := exteriorSeries l (1 + pairIndex j k)

/-- After the slope and 14 potential columns come 13 blocks of 95 Chebyshev
coefficients. Pair number 1, namely (2,1), is skipped. -/
def profileCoeff (l : ℝ) (j k n : ℕ) : ℝ :=
  exteriorSeries l (15 + 95 * (pairIndex j k - 1) + n)

end Karman.Wake.Base
