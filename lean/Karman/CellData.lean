import Karman.Sha256
import Karman.RotationData
import Mathlib

/-! # The separation cell table as Lean data, pinned by SHA-256

`tools/cell_dump.py K PAR OUT` (notes/lean/cell-dump.md) writes, for the verified separation cells of
`oscillation/proof/cells.py` (karman 26d4411), the files `data/cells/cells-<k><e|o>.txt` (k = 1 … 12);
`tools/mesh_dump.py` writes the knots `data/cells/mesh-sep{1,2}.txt` (k = 1: sep1; k ≥ 2: sep2). Their
SHA-256 digests are the lines of `data/cells/SHA256`. Every number in these files is a binary64 double
written by Python's `float.hex()`, except the header `gamma`, which is `repr` of a double (shortest
round-trip decimal).

Contents.
* `hexQ`: exact value of a `float.hex()` string; `decQ`: exact value of a decimal string; `roundF64`:
  round-to-nearest-even onto binary64 (finite range), used to read the header `gamma` back as its double.
* `CellRec`, `parseCells`, `parseHeader`, `parseMesh`; accessors of the `par0` boxes in the convention of
  `fe.hh` l. 47–53: an interval I is stored as (l, h) meaning [−l, h], so entry 2i of `par0` is −lo and
  entry 2i+1 is hi of the i-th box of (1/τ, ob, Re zb, Im zb).
* `CellFile k par`, `MeshFile sep`: a file is a parameter, a string together with the premise that its
  UTF-8 bytes have the digest of `data/cells/SHA256`. The kernel never evaluates a file.

What the compiled `#guard`s at the end check, on the files read by `include_str` (compiled evaluation
only; no theorem depends on these strings):
* the digest of each of the 26 files equals `cellDigest` / `meshDigest` (so the guarded strings are the
  pinned files);
* for each k, the `o` file equals the `e` file past its first (header) line, and the two headers differ only
  in the parity letter; so every check below on `cells-<k>e.txt` holds for `cells-<k>o.txt`;
* for each `e` file: it parses; the header has `nx`, `nt` of the mesh (464, 50 for k = 1; 160, 31 else) and
  the number of cells, of kind 1 and kind 2 cells and of `Y` lines given below; `cellOK` holds for every
  cell (index box inside the grid, kind ≤ 2, d ≤ 0 on kind 0, kind 2 one element with degrees ≤ 7,
  kind 1 degrees 0, n = 2(1+mx)(1+mt), r lines of n entries, 0 < lo(1/τ) ≤ hi(1/τ), ob and zb boxes
  degenerate (lo = hi), cost ≥ 0, price ≥ 0); the `seen == 1` cover (every element (i, j), i < nx,
  j < nt, in exactly one cell);
* the header gamma, rounded to binary64, equals `rotGammaQ k`, for all k = 1 … 12 (both parities, by the
  header equality above), and `rotGamma k = rotGammaQ k` is a theorem (`rotGamma_eq`);
* both meshes parse with nx + 1 and nt + 1 knots, bx 0 = 0, bt 0 = 0, bt nt = fl(π), both strictly
  increasing.

Counts (cells, kind 1, kind 2, Y lines) per k, also computed by an independent Python reading:
1: 1480, 1149, 169, 1479;  2: 748, 483, 171, 885;  3: 614, 465, 75, 593;  4: 479, 403, 33, 442;
5: 387, 345, 8, 342;  6: 327, 287, 0, 276;  7: 274, 247, 0, 234;  8: 228, 207, 0, 186;
9: 194, 176, 0, 153;  10: 165, 144, 0, 127;  11: 136, 118, 0, 99;  12: 158, 113, 21, 138.
Some kind-1 cells consist of a single element (all k except 10 and 11); `cellOK` does not require
more than one element for kind 1.
-/

namespace Karman.Wake.CellData

/-! ## Exact number parsers -/

/-- Value of a hexadecimal digit. -/
def hexVal (c : Char) : Option ℕ :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none

/-- Value of a decimal digit. -/
def decVal (c : Char) : Option ℕ :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48) else none

/-- A nonempty digit string in base `b` with digit map `v`. -/
def digitsNat (v : Char → Option ℕ) (b : ℕ) : List Char → Option ℕ
  | [] => none
  | c :: cs => cs.foldl (fun acc c => acc.bind fun a => (v c).map (b * a + ·)) (v c)

/-- A signed decimal integer (`+` or `-` optional). -/
def decInt : List Char → Option ℤ
  | '-' :: t => (digitsNat decVal 10 t).map fun n => -(n : ℤ)
  | '+' :: t => (digitsNat decVal 10 t).map fun n => (n : ℤ)
  | t => (digitsNat decVal 10 t).map fun n => (n : ℤ)

/-- 2^e for an integer exponent, as a rational. -/
def pow2 (e : ℤ) : ℚ := if 0 ≤ e then (2 : ℚ) ^ e.toNat else 1 / (2 : ℚ) ^ (-e).toNat

/-- 10^e for an integer exponent, as a rational. -/
def pow10 (e : ℤ) : ℚ := if 0 ≤ e then (10 : ℚ) ^ e.toNat else 1 / (10 : ℚ) ^ (-e).toNat

/-- Exact value of a string written by Python's `float.hex()` for a finite double:
`[-]0x<h>[.<hhh>]p<±e>`, value ±(h.hhh)₁₆ · 2^e. Anything else (`inf`, `nan`, malformed) is `none`. -/
def hexQ (s : String) : Option ℚ :=
  let (neg, t) : Bool × List Char := match s.toList with
    | '-' :: t => (true, t)
    | t => (false, t)
  match t with
  | '0' :: 'x' :: rest =>
    match rest.span (· ≠ 'p') with
    | (mant, 'p' :: ex) =>
      match mant.span (· ≠ '.') with
      | (ip, fp') =>
        let fp := match fp' with | '.' :: f => f | _ => []
        let okDot := match fp' with | [] => true | '.' :: f => !f.isEmpty | _ => false
        if !okDot || ip.isEmpty then none else do
          let m ← digitsNat hexVal 16 (ip ++ fp)
          let e ← decInt ex
          let v : ℚ := (m : ℚ) / (16 : ℚ) ^ fp.length * pow2 e
          return if neg then -v else v
    | _ => none
  | _ => none

/-- Exact value of a decimal string `[-]ddd[.ddd][e[±]dd]` (as `repr` of a float writes it). -/
def decQ (s : String) : Option ℚ :=
  let (neg, t) : Bool × List Char := match s.toList with
    | '-' :: t => (true, t)
    | t => (false, t)
  let (mant, ex) := t.span (fun c => c ≠ 'e' ∧ c ≠ 'E')
  let (ip, fp') := mant.span (· ≠ '.')
  let fp := match fp' with | '.' :: f => f | _ => []
  let okDot := match fp' with | [] => true | '.' :: _ => true | _ => false
  if !okDot || (ip ++ fp).isEmpty then none else do
    let m ← digitsNat decVal 10 (ip ++ fp)
    let e ← match ex with
      | [] => some (0 : ℤ)
      | _ :: x => decInt x
    let v : ℚ := (m : ℚ) / (10 : ℚ) ^ fp.length * pow10 e
    return if neg then -v else v

/-- The exponent e with 2^e ≤ q < 2^(e+1), for q > 0. -/
def log2Q (q : ℚ) : ℤ :=
  let e : ℤ := (q.num.natAbs.log2 : ℤ) - (q.den.log2 : ℤ)
  if q < pow2 e then e - 1 else e

/-- Round a nonnegative rational to an integer, ties to even. -/
def roundEven (x : ℚ) : ℕ :=
  let f := x.floor.toNat
  let r := x - f
  if r < 1 / 2 then f else if 1 / 2 < r then f + 1 else if f % 2 = 0 then f else f + 1

/-- Round a rational to the nearest binary64 double, ties to even (normal and subnormal range; overflow to
infinity, absent from the data, is not modelled). -/
def roundF64 (q : ℚ) : ℚ :=
  let a := |q|
  if a = 0 then 0 else
    let s : ℤ := min (52 - log2Q a) 1074
    let v : ℚ := (roundEven (a * pow2 s) : ℚ) * pow2 (-s)
    if q < 0 then -v else v

-- Controls of the parsers (compiled evaluation; values from Python's `fractions.Fraction(float)`).
#guard hexQ "0x1.8p+1" = some 3
#guard hexQ "0x0.0p+0" = some 0
#guard hexQ "-0x0.0p+0" = some 0
#guard hexQ "0x1.999999999999ap-4" = some (3602879701896397 / 36028797018963968)
#guard hexQ "-0x1.3f79cf2982007p-10" = some (-5620278014517255 / 4611686018427387904)
#guard hexQ "0x1.921fb54442d18p+1" = some (884279719003555 / 281474976710656)
#guard hexQ "0x0.0000000000001p-1022" = some (1 / 2 ^ 1074)
-- One ulp apart: the neighbour parses to the next double, not to the same value.
#guard hexQ "-0x1.3f79cf2982008p-10" = some (-702534751814657 / 576460752303423488)
#guard hexQ "-0x1.3f79cf2982008p-10" ≠ hexQ "-0x1.3f79cf2982007p-10"
#guard (do let a ← hexQ "-0x1.3f79cf2982007p-10"; let b ← hexQ "-0x1.3f79cf2982008p-10"; pure (a - b)) =
  some (1 / 2 ^ 62)
-- Malformed or non-finite strings are rejected.
#guard hexQ "inf" = none
#guard hexQ "nan" = none
#guard hexQ "0x1.p+1" = none
#guard hexQ "0x1.8" = none
#guard hexQ "1.5" = none
#guard decQ "0.1" = some (1 / 10)
#guard decQ "1.1163740239776734e-09" = some (11163740239776734 / 10 ^ 25)
#guard decQ "-2.5e+3" = some (-2500)
#guard decQ "1e5x" = none
#guard roundF64 (1 / 10) = 3602879701896397 / 36028797018963968
#guard roundF64 (1 / 3) = 6004799503160661 / 18014398509481984
#guard roundF64 (-1 / 3) = -6004799503160661 / 18014398509481984
#guard roundF64 (49 / 10 ^ 325) = 1 / 2 ^ 1074
#guard roundF64 (1 + 1 / 2 ^ 53) = 1
#guard roundF64 (1 + 3 / 2 ^ 53) = 1 + 1 / 2 ^ 51
#guard roundF64 (884279719003555 / 281474976710656) = 884279719003555 / 281474976710656
#guard roundF64 (1 / 3) ≠ 6004799503160660 / 18014398509481984

/-! ## Records and parsers -/

/-- One line `cell …` of a cell file, with its `Y` lines. For kind 0 the file gives only (i0, i1, j0, j1,
kind, d); the other fields are then 0, `par0 = 0` and `Y = []`. `Y` is as written: `r` lines, each the n
entries of one column of the program's n × r matrix Y. -/
structure CellRec where
  i0 : ℕ
  i1 : ℕ
  j0 : ℕ
  j1 : ℕ
  kind : ℕ
  d : ℚ
  mx : ℕ
  mt : ℕ
  par0 : Fin 8 → ℚ
  cost : ℚ
  price : ℚ
  r : ℕ
  n : ℕ
  Y : List (List ℚ)

namespace CellRec

/-- Lower end of the box of 1/τ (`par0` entry 0 is −lo). -/
def invTauLo (c : CellRec) : ℚ := -c.par0 0
/-- Upper end of the box of 1/τ. -/
def invTauHi (c : CellRec) : ℚ := c.par0 1
/-- Lower end of the box of ob. -/
def obLo (c : CellRec) : ℚ := -c.par0 2
/-- ob: the upper end of its box (the boxes of ob, Re zb, Im zb are degenerate on the dumped files, checked
below by `cellOK`). -/
def ob (c : CellRec) : ℚ := c.par0 3
/-- Lower end of the box of Re zb. -/
def zbReLo (c : CellRec) : ℚ := -c.par0 4
/-- Re zb (upper end of its box). -/
def zbRe (c : CellRec) : ℚ := c.par0 5
/-- Lower end of the box of Im zb. -/
def zbImLo (c : CellRec) : ℚ := -c.par0 6
/-- Im zb (upper end of its box). -/
def zbIm (c : CellRec) : ℚ := c.par0 7

end CellRec

/-- The header line `cells k par p P karman REV nx NX nt NT gamma G`; `gamma` is the exact value of the
decimal G (round it with `roundF64` to get the program's double). -/
structure CellHeader where
  k : ℕ
  par : String
  p : ℕ
  rev : String
  nx : ℕ
  nt : ℕ
  gamma : ℚ

/-- Split into lines, and lines into space-separated tokens (empty lines dropped). -/
def tokens (s : String) : List (List String) :=
  ((s.splitOn "\n").filter (· ≠ "")).map (·.splitOn " ")

def natTok (s : String) : Option ℕ := digitsNat decVal 10 s.toList

def parseHeader (t : List String) : Option CellHeader :=
  match t with
  | ["cells", k, par, "p", p, "karman", rev, "nx", nx, "nt", nt, "gamma", g] => do
    return ⟨← natTok k, par, ← natTok p, rev, ← natTok nx, ← natTok nt, ← decQ g⟩
  | _ => none

/-- Group the body lines: each `cell` line with the `Y` lines that follow it. `source` lines are skipped;
any other line is an error. -/
def group (ls : List (List String)) : Option (List (List String × List (List String))) :=
  let step (acc : Option (List (List String × List (List String)))) (l : List String) :
      Option (List (List String × List (List String))) := do
    let a ← acc
    match l with
    | "cell" :: t => some ((t, []) :: a)
    | "Y" :: t =>
      match a with
      | (c, ys) :: a' => some ((c, t :: ys) :: a')
      | [] => none
    | "source" :: _ => some a
    | _ => none
  (ls.foldl step (some [])).map fun a => (a.map fun p => (p.1, p.2.reverse)).reverse

/-- Parse one cell from its `cell` line tokens (without the word `cell`) and its `Y` lines. -/
def parseCell (t : List String) (ys : List (List String)) : Option CellRec :=
  let a := t.toArray
  let g (i : ℕ) : String := a.getD i ""
  if a.size = 7 ∧ g 4 = "0" ∧ g 5 = "d" ∧ ys = [] then do
    return { i0 := ← natTok (g 0), i1 := ← natTok (g 1), j0 := ← natTok (g 2), j1 := ← natTok (g 3),
             kind := 0, d := ← hexQ (g 6), mx := 0, mt := 0, par0 := fun _ => 0, cost := 0, price := 0,
             r := 0, n := 0, Y := [] }
  else if a.size = 27 ∧ g 5 = "d" ∧ g 7 = "deg" ∧ g 10 = "par0" ∧ g 19 = "cost" ∧ g 21 = "price" ∧
      g 23 = "rows" ∧ g 25 = "n" then do
    let p ← ((List.range 8).map fun i => hexQ (g (11 + i))).mapM id
    let Y ← ys.mapM fun y => y.mapM hexQ
    return { i0 := ← natTok (g 0), i1 := ← natTok (g 1), j0 := ← natTok (g 2), j1 := ← natTok (g 3),
             kind := ← natTok (g 4), d := ← hexQ (g 6), mx := ← natTok (g 8), mt := ← natTok (g 9),
             par0 := fun i => p.getD i.val 0, cost := ← hexQ (g 20), price := ← hexQ (g 22),
             r := ← natTok (g 24), n := ← natTok (g 26), Y := Y }
  else none

/-- Parse a cell file: the header line first (checked by `parseHeader`), then `source` lines (skipped) and
the cells. -/
def parseCells (s : String) : Option (List CellRec) :=
  match tokens s with
  | h :: body => do
    let _ ← parseHeader h
    let gs ← group body
    gs.mapM fun p => parseCell p.1 p.2
  | [] => none

/-- Header of a cell file. -/
def cellHeader (s : String) : Option CellHeader :=
  match tokens s with
  | h :: _ => parseHeader h
  | [] => none

/-- Parse a mesh file (`mesh …`, `token …`, `bx …`, `bt …`): the knots bx (ξ = log r) and bt (stored
angles; the true angle is bt · π / fl(π)). -/
def parseMesh (s : String) : Option (List ℚ × List ℚ) :=
  match tokens s with
  | ("mesh" :: _) :: ("token" :: _) :: ("bx" :: bx) :: ("bt" :: bt) :: [] => do
    return (← bx.mapM hexQ, ← bt.mapM hexQ)
  | _ => none

/-- (nx, nt) of the header of a mesh file. -/
def meshSize (s : String) : Option (ℕ × ℕ) :=
  match tokens s with
  | ["mesh", _, "karman", _, "nx", nx, "nt", nt] :: _ => do return (← natTok nx, ← natTok nt)
  | _ => none

/-- fl(π), the binary64 double 3.141592653589793 = 0x1.921fb54442d18p+1 (`common.ANGLE`). -/
def flPiQ : ℚ := 884279719003555 / 281474976710656

/-- The true angle of a stored angular knot: bt · π / fl(π). -/
noncomputable def scaledAngle (b : ℚ) : ℝ := (b : ℝ) * Real.pi / (flPiQ : ℝ)

theorem scaledAngle_flPi : scaledAngle flPiQ = Real.pi := by
  unfold scaledAngle
  have : (flPiQ : ℝ) ≠ 0 := by norm_num [flPiQ]
  field_simp

theorem scaledAngle_zero : scaledAngle 0 = 0 := by simp [scaledAngle]

/-! ## Checks on parsed data (Boolean, evaluated by the guards) -/

/-- The per-cell shape and box conditions listed in the module docstring. -/
def cellOK (nx nt : ℕ) (c : CellRec) : Bool :=
  decide (c.i0 < c.i1 ∧ c.i1 ≤ nx ∧ c.j0 < c.j1 ∧ c.j1 ≤ nt ∧ c.kind ≤ 2) &&
  (if c.kind = 0 then decide (c.d ≤ 0)
   else
    decide (c.kind = 1 → c.mx = 0 ∧ c.mt = 0) &&
    decide (c.kind = 2 → c.i1 = c.i0 + 1 ∧ c.j1 = c.j0 + 1 ∧ c.mx ≤ 7 ∧ c.mt ≤ 7) &&
    decide (c.n = 2 * (1 + c.mx) * (1 + c.mt)) &&
    decide (c.Y.length = c.r) && c.Y.all (fun y => decide (y.length = c.n)) &&
    decide (0 < c.invTauLo ∧ c.invTauLo ≤ c.invTauHi) &&
    decide (c.obLo = c.ob ∧ c.zbReLo = c.zbRe ∧ c.zbImLo = c.zbIm) &&
    decide (0 ≤ c.cost ∧ 0 ≤ c.price))

/-- Number of cells containing the element (i, j), for every element, as one array of length nx·nt
(index i·nt + j). -/
def coverCounts (nx nt : ℕ) (cs : List CellRec) : Array ℕ :=
  cs.foldl (fun a c =>
    (List.range (c.i1 - c.i0)).foldl (fun a di =>
      (List.range (c.j1 - c.j0)).foldl (fun a dj =>
        a.modify ((c.i0 + di) * nt + (c.j0 + dj)) (· + 1)) a) a) (Array.replicate (nx * nt) 0)

/-- `seen == 1` (cells.py l. 95): every element (i, j), i < nx, j < nt, lies in exactly one cell (and no
cell leaves the grid, by `cellOK`). -/
def coverOK (nx nt : ℕ) (cs : List CellRec) : Bool :=
  (coverCounts nx nt cs).all (· == 1)

/-- (cells, kind-1 cells, kind-2 cells, Y lines). -/
def counts (cs : List CellRec) : ℕ × ℕ × ℕ × ℕ :=
  (cs.length, (cs.filter (·.kind = 1)).length, (cs.filter (·.kind = 2)).length,
    (cs.map (·.Y.length)).sum)

/-- Strictly increasing. -/
def increasing : List ℚ → Bool
  | a :: b :: t => decide (a < b) && increasing (b :: t)
  | _ => true

/-- The mesh checks: nx + 1 and nt + 1 knots, bx 0 = 0, bt 0 = 0, bt nt = fl(π), both increasing. -/
def meshOK (nx nt : ℕ) (m : List ℚ × List ℚ) : Bool :=
  decide (m.1.length = nx + 1 ∧ m.2.length = nt + 1 ∧ m.1.head? = some 0 ∧ m.2.head? = some 0 ∧
    m.2.getLast? = some flPiQ) && increasing m.1 && increasing m.2

/-- All checks of one cell file against its k, parity letter, mesh size and expected counts. -/
def fileOK (k : ℕ) (par : String) (nx nt : ℕ) (cnt : ℕ × ℕ × ℕ × ℕ) (s : String) : Bool :=
  match cellHeader s, parseCells s with
  | some h, some cs =>
    decide (h.k = k ∧ h.par = par ∧ h.nx = nx ∧ h.nt = nt ∧ counts cs = cnt) &&
    cs.all (cellOK nx nt) && coverOK nx nt cs
  | _, _ => false

/-- The file text after its first line. -/
def tail (s : String) : String := "\n".intercalate (s.splitOn "\n").tail

/-- The first line. -/
def headLine (s : String) : String := (s.splitOn "\n").headD ""

/-! ## The program's gamma -/

/-- `rotGamma k` (RotationData.lean) as rationals. -/
def rotGammaQ : ℕ → ℚ
  | 1 => 4681339687960033 / 1208925819614629174706176
  | 2 => 2699226763867381 / 2417851639229258349412352
  | 3 => 4872081548436719 / 9671406556917033397649408
  | 4 => 173384839016797 / 604462909807314587353088
  | 5 => 7162510823678543 / 38685626227668133590597632
  | 6 => 2498848227401611 / 19342813113834066795298816
  | 7 => 4522400396877439 / 38685626227668133590597632
  | 8 => 5607989390974513 / 77371252455336267181195264
  | 9 => 8801278413777491 / 154742504910672534362390528
  | 10 => 7057443949655465 / 154742504910672534362390528
  | 11 => 2884965924914991 / 77371252455336267181195264
  | 12 => 6794645436961563 / 618970019642690137449562112
  | _ => 0

theorem rotGamma_eq (k : ℕ) (hk : k ≤ 12) : Karman.Wake.rotGamma k = (rotGammaQ k : ℝ) := by
  interval_cases k <;> norm_num [Karman.Wake.rotGamma, rotGammaQ]

/-- The header gamma read back as the program's double. -/
def headerGamma (s : String) : Option ℚ := (cellHeader s).map fun h => roundF64 h.gamma

/-! ## The files as parameters pinned by their digests -/

/-- The lines of `data/cells/SHA256` for `cells-<k><e|o>.txt` (`par = true`: the file with letter `e`, the
convention of `rotUpper`). -/
def cellDigest : ℕ → Bool → String
  | 1, true => "df032c213c3ea9b8a13fa7b1f215697ab873dbc6dd2e651cb16986c5234fe424"
  | 1, false => "96ae7ef88991f3fc341dd83dd0ae299db7853a06c54374cb9b81ad554fda4b09"
  | 2, true => "cab803d0928c3c083b09e81363ba6f4bab298d837f6efd70183b416202345d3c"
  | 2, false => "d809a68211b7f9805a857b7dc139fc7c769b9125314e797ff02f19e9a36683e1"
  | 3, true => "c6c5bb5f9dff94cb4f52194e32b121ac3bcdb353d10ba935b291a54d11e2c5bc"
  | 3, false => "3c7f75ef2d3f0c636132f53399710023ee741bcca2cb44b951595bf5a0aca7cb"
  | 4, true => "c7bb49fffd083286b39bcc5f1ef1d16f74013be8f27dc956d23ce5be8dd74f96"
  | 4, false => "f4a8897c101d83b1fdf421dcb8fc1dcd2a6606b38eee7a33b71986beb59d9f35"
  | 5, true => "c2914abb682ca43bda1d224e1b8611097e4bacc85beca8cdb3746994129c9706"
  | 5, false => "71b49360dc9177c4690334025ad07d628b2499e1493456f47792216f219dd771"
  | 6, true => "e6eeb8d5cd1936bab41f9116ef7a360c693f7759f640736e04aec220c459ccad"
  | 6, false => "2b8a63837cdda92290acf4af3612a2e590fdf1498594c6a620eefeaf9545020d"
  | 7, true => "f85133047a52599118336f05e6e78f0027b91b2b20b2f2f27f18addeeb51a035"
  | 7, false => "43c6e7e825f1bf38e3d42d8c3b45ec2e16c8d91f637a25f5f292aeae24957877"
  | 8, true => "d8098ac2316bf710c60f523e6369be029ca150eb76fc276bb914c784f870c414"
  | 8, false => "513cd1f6926abe52a2e2e21dcfd921dd3250b09684fd6cfec663ab5421e008d5"
  | 9, true => "3a439c2ef15e5792dc336cd6d5f7b2062b409015ace2ba5ddd2c131f0dbc6a36"
  | 9, false => "43d9b0c9679afc49d7cffa5ae9e9955133e36a039f3bbcd38ceacfa247658cc8"
  | 10, true => "4365445cdaf0da14875b1c2a41ec06d112e5ab87e7f1f92866f166676cac6b5f"
  | 10, false => "c25dd1eaa6603e28674899d9cef5b68df6f61ce92aa2917e12b3f303481a3960"
  | 11, true => "da5ee5ee394b2b63add16e7aa2a26fc8b27be17962b9fa8d215f74703c36de02"
  | 11, false => "13a44f087d5760cb3dacd41d737890ebdcd4340165dcd50a60c6abaf4477134c"
  | 12, true => "c0907a80bf48e7608132cb067ec51db07fd8e2b99a75c3220f6d4e5a4e498795"
  | 12, false => "71193e786347f4c86f8fa11fc4098c620c041388c9cec3c9edfcbbcc4bb2973a"
  | _, _ => ""

/-- The lines of `data/cells/SHA256` for `mesh-sep1.txt` and `mesh-sep2.txt`. -/
def meshDigest : ℕ → String
  | 1 => "b17a422f1b772894daa8d9b0b265eacef4b03d410fb5781d828568f547a836a8"
  | 2 => "9f04fd0cf09fcfe6faa62d8150ead148271cba7ae233fb5c0b28be36a280c039"
  | _ => ""

/-- The cell file of harmonic k and parity `par` (true: letter `e`): its text, pinned by its digest. -/
def CellFile (k : ℕ) (par : Bool) : Type := { s : String // Sha256.hex s.toUTF8 = cellDigest k par }

/-- The mesh file `mesh-sep<sep>.txt`: its text, pinned by its digest. -/
def MeshFile (sep : ℕ) : Type := { s : String // Sha256.hex s.toUTF8 = meshDigest sep }

/-- The mesh of harmonic k: sep1 for k = 1, sep2 for k ≥ 2. -/
def meshSep (k : ℕ) : ℕ := if k = 1 then 1 else 2

/-- The mesh files of the two separation grids. -/
abbrev MeshSep1 : Type := MeshFile 1
abbrev MeshSep2 : Type := MeshFile 2

/-- The cells of a pinned file (empty if it did not parse; the guards below show the pinned files parse). -/
def CellFile.cells {k : ℕ} {par : Bool} (F : CellFile k par) : List CellRec := (parseCells F.1).getD []

/-- The header of a pinned cell file. -/
def CellFile.header {k : ℕ} {par : Bool} (F : CellFile k par) : Option CellHeader := cellHeader F.1

/-- The knots (bx, bt) of a pinned mesh file. -/
def MeshFile.knots {sep : ℕ} (M : MeshFile sep) : List ℚ × List ℚ := (parseMesh M.1).getD ([], [])

/-- Knot ξ = bx i of a pinned mesh file, as a real. -/
noncomputable def MeshFile.bx {sep : ℕ} (M : MeshFile sep) (i : ℕ) : ℝ := (M.knots.1.getD i 0 : ℝ)

/-- The true angle of knot j of a pinned mesh file: bt j · π / fl(π). -/
noncomputable def MeshFile.theta {sep : ℕ} (M : MeshFile sep) (j : ℕ) : ℝ :=
  scaledAngle (M.knots.2.getD j 0)

/-! ## Guards on the files (compiled evaluation through `include_str`; the kernel never reads them) -/

private def c1e : String := include_str "../../data/cells/cells-1e.txt"
private def c1o : String := include_str "../../data/cells/cells-1o.txt"
private def c2e : String := include_str "../../data/cells/cells-2e.txt"
private def c2o : String := include_str "../../data/cells/cells-2o.txt"
private def c3e : String := include_str "../../data/cells/cells-3e.txt"
private def c3o : String := include_str "../../data/cells/cells-3o.txt"
private def c4e : String := include_str "../../data/cells/cells-4e.txt"
private def c4o : String := include_str "../../data/cells/cells-4o.txt"
private def c5e : String := include_str "../../data/cells/cells-5e.txt"
private def c5o : String := include_str "../../data/cells/cells-5o.txt"
private def c6e : String := include_str "../../data/cells/cells-6e.txt"
private def c6o : String := include_str "../../data/cells/cells-6o.txt"
private def c7e : String := include_str "../../data/cells/cells-7e.txt"
private def c7o : String := include_str "../../data/cells/cells-7o.txt"
private def c8e : String := include_str "../../data/cells/cells-8e.txt"
private def c8o : String := include_str "../../data/cells/cells-8o.txt"
private def c9e : String := include_str "../../data/cells/cells-9e.txt"
private def c9o : String := include_str "../../data/cells/cells-9o.txt"
private def c10e : String := include_str "../../data/cells/cells-10e.txt"
private def c10o : String := include_str "../../data/cells/cells-10o.txt"
private def c11e : String := include_str "../../data/cells/cells-11e.txt"
private def c11o : String := include_str "../../data/cells/cells-11o.txt"
private def c12e : String := include_str "../../data/cells/cells-12e.txt"
private def c12o : String := include_str "../../data/cells/cells-12o.txt"
private def m1 : String := include_str "../../data/cells/mesh-sep1.txt"
private def m2 : String := include_str "../../data/cells/mesh-sep2.txt"

/-- (k, e file, o file). -/
private def files : List (ℕ × String × String) :=
  [(1, c1e, c1o), (2, c2e, c2o), (3, c3e, c3o), (4, c4e, c4o), (5, c5e, c5o), (6, c6e, c6o),
   (7, c7e, c7o), (8, c8e, c8o), (9, c9e, c9o), (10, c10e, c10o), (11, c11e, c11o), (12, c12e, c12o)]

-- Digests: the guarded strings are the pinned files.
#guard files.all fun (k, e, o) =>
  Sha256.hex e.toUTF8 == cellDigest k true && Sha256.hex o.toUTF8 == cellDigest k false
#guard Sha256.hex m1.toUTF8 = meshDigest 1
#guard Sha256.hex m2.toUTF8 = meshDigest 2
-- Control: a one-character change of a file changes its digest.
#guard Sha256.hex (c12e.push ' ').toUTF8 ≠ cellDigest 12 true

-- The o file equals the e file past the header line; the headers differ only in the parity letter.
#guard files.all fun (k, e, o) =>
  tail e == tail o && headLine o == (headLine e).replace s!"cells {k} e " s!"cells {k} o " &&
  headLine o != headLine e

-- Header gamma (rounded to binary64) = rotGammaQ k, all twelve k.
#guard files.all fun (k, e, _) => headerGamma e == some (rotGammaQ k)
-- Control: the neighbouring double is not accepted.
#guard headerGamma c2e ≠ some (rotGammaQ 2 + 1 / 2 ^ 82)
#guard headerGamma c2e ≠ some (rotGammaQ 3)

-- Meshes.
#guard meshSize m1 = some (464, 50)
#guard meshSize m2 = some (160, 31)
#guard (parseMesh m1).map (meshOK 464 50) = some true
#guard (parseMesh m2).map (meshOK 160 31) = some true

-- The e files: header, counts (cells, kind 1, kind 2, Y lines), `cellOK` on every cell, `seen == 1` cover.
#guard fileOK 1 "e" 464 50 (1480, 1149, 169, 1479) c1e
#guard fileOK 2 "e" 160 31 (748, 483, 171, 885) c2e
#guard fileOK 3 "e" 160 31 (614, 465, 75, 593) c3e
#guard fileOK 4 "e" 160 31 (479, 403, 33, 442) c4e
#guard fileOK 5 "e" 160 31 (387, 345, 8, 342) c5e
#guard fileOK 6 "e" 160 31 (327, 287, 0, 276) c6e
#guard fileOK 7 "e" 160 31 (274, 247, 0, 234) c7e
#guard fileOK 8 "e" 160 31 (228, 207, 0, 186) c8e
#guard fileOK 9 "e" 160 31 (194, 176, 0, 153) c9e
#guard fileOK 10 "e" 160 31 (165, 144, 0, 127) c10e
#guard fileOK 11 "e" 160 31 (136, 118, 0, 99) c11e
#guard fileOK 12 "e" 160 31 (158, 113, 21, 138) c12e
-- Controls that must fail as stated, so are guarded negated: a wrong count, the cover without the first
-- cell, and a wrong grid width.
#guard !fileOK 12 "e" 160 31 (158, 113, 21, 139) c12e
#guard ((parseCells c12e).map fun cs => coverOK 160 31 cs.tail) = some false
#guard !fileOK 12 "e" 160 30 (158, 113, 21, 138) c12e

#print axioms rotGamma_eq
#print axioms scaledAngle_flPi

end Karman.Wake.CellData
