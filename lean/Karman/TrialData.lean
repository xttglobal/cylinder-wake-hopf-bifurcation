import Karman.Sha256
import Mathlib

/-! # The trial archives as a pinned Lean parameter

The twelve trial streams of the jet table are the columns of two complex binary64 arrays of
`trialRows = 2 835 926` rows and six columns (direct `jetCu_ab.npz`, adjoint `jetCz_ab.npz`, column j the
order (a,b) of `trial-stream-spec.md` §1). The program hashes each stacked array, C order, raw
little-endian bytes (`jetcheck.py:20–29`): direct `82bc53cc…`, adjoint `d74acdfd…`; these are the `trials`
entries of `jetC_data.npz` (SHA-256 b483ffd5…).

Design (ledger, "Large arrays"): the array is a parameter `TrialArchive`, a function from (side, row,
column) to the pair of binary64 words, with one premise per side: `Sha256.hex (encodeRows (words k)
trialRows) = digest k`. That premise is an exact identity about finite data, tested by `sha256sum` on the pinned
files (and by the evaluator `notes/lean/trial_stream_eval.py`); the kernel never evaluates it. Coefficients are
the exact values of the words (`f64`). Controls below: the decoder on known words, and the encoder against
numpy's bytes for a 2 × 6 sample (digest computed with `hashlib` on `a.tobytes()`).
-/

namespace Karman.Wake.TrialData

/-- Exact value of a finite IEEE binary64 word (infinities and NaNs, absent from the data, read as 0). -/
def f64Q (w : UInt64) : ℚ :=
  let n : ℕ := w.toNat
  let s : ℕ := n / 2 ^ 63
  let e : ℕ := (n / 2 ^ 52) % 2048
  let m : ℕ := n % 2 ^ 52
  let v : ℚ :=
    if e = 0 then (m : ℚ) / 2 ^ 1074
    else if e = 2047 then 0
    else if e ≥ 1075 then ((2 ^ 52 + m : ℕ) : ℚ) * 2 ^ (e - 1075)
    else ((2 ^ 52 + m : ℕ) : ℚ) / 2 ^ (1075 - e)
  if s = 1 then -v else v

#guard f64Q 0x3ff0000000000000 = 1
#guard f64Q 0xbfe0000000000000 = -1/2
#guard f64Q 0x3fb999999999999a = 3602879701896397 / 36028797018963968
#guard f64Q 0x3fd5555555555555 = 6004799503160661 / 18014398509481984
#guard f64Q 0x0000000000000001 = 1 / 2 ^ 1074
#guard f64Q 0x4202a05f20000000 = 10000000000
#guard f64Q 0xc01c000000000000 = -7
#guard f64Q 0x3ff0000000000000 ≠ 2

/-- Little-endian bytes of a word. -/
def le8 (w : UInt64) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((w.toNat / 256 ^ i) % 256)

/-- C-order raw bytes of `rows` rows of six complex binary64 numbers (real word, then imaginary word). -/
def encodeRows (w : ℕ → Fin 6 → UInt64 × UInt64) (rows : ℕ) : ByteArray :=
  ⟨((List.range rows).flatMap fun n =>
      (List.finRange 6).flatMap fun j => le8 (w n j).1 ++ le8 (w n j).2).toArray⟩

/-- Control sample: numpy `[[1+2j, -.5, .1-3j, 2^-1074, 0, -0.-0.j], [1e10+1j, 3.25j, -7+.125j, 1/3, 2j,
-1-1j]]`, whose `tobytes()` has SHA-256 4c7ce686…. -/
def sample : ℕ → Fin 6 → UInt64 × UInt64 := fun n j =>
  match n, j.val with
  | 0, 0 => (0x3ff0000000000000, 0x4000000000000000)
  | 0, 1 => (0xbfe0000000000000, 0)
  | 0, 2 => (0x3fb999999999999a, 0xc008000000000000)
  | 0, 3 => (1, 0)
  | 0, 4 => (0, 0)
  | 0, _ => (0x8000000000000000, 0x8000000000000000)
  | _, 0 => (0x4202a05f20000000, 0x3ff0000000000000)
  | _, 1 => (0, 0x400a000000000000)
  | _, 2 => (0xc01c000000000000, 0x3fc0000000000000)
  | _, 3 => (0x3fd5555555555555, 0)
  | _, 4 => (0, 0x4000000000000000)
  | _, _ => (0xbff0000000000000, 0xbff0000000000000)

#guard Sha256.hex (encodeRows sample 2) =
  "4c7ce686595e83941bca0ba456b95f842a5a50e762c4243499703dbbd11d4869"
-- Must differ: one swapped word.
#guard Sha256.hex (encodeRows (fun n j => if n = 0 ∧ j = 0 then (0x4000000000000000, 0x3ff0000000000000)
  else sample n j) 2) ≠ "4c7ce686595e83941bca0ba456b95f842a5a50e762c4243499703dbbd11d4869"

/-- Rows of each stacked trial array (`N + 1`, the last row zero). -/
def trialRows : ℕ := 2835926

/-- The program's digests of the stacked direct (k = 0) and adjoint (k = 1) arrays. -/
def trialDigest : Fin 2 → String
  | 0 => "82bc53cc0c4ea119c9192e9aa75d3409f984b3ee232ed47673c10a5644f9090b"
  | 1 => "d74acdfdc9d90027e1d6958039c2affc250ca5b94f6de7ea23db8c0f8b28eefc"

/-- The trial archives: words of side k, row n, column j, pinned by the program's digests. -/
structure TrialArchive where
  words : Fin 2 → ℕ → Fin 6 → UInt64 × UInt64
  pinned : ∀ k, Sha256.hex (encodeRows (words k) trialRows) = trialDigest k

/-- The coefficient x_{k,j}[n] of the archive, exactly. -/
noncomputable def TrialArchive.coeff (A : TrialArchive) (k : Fin 2) (j : Fin 6) (n : ℕ) : ℂ :=
  ⟨(f64Q (A.words k n j).1 : ℝ), (f64Q (A.words k n j).2 : ℝ)⟩

end Karman.Wake.TrialData
