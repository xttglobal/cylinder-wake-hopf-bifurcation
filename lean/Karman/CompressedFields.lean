import Karman.TrialFields

/-! # The compressed trials C₀ l j from the pinned `modeC.npz`

`notes/lean/compressed-trials-spec.md`. The archive `modeC.npz` (record `certificates/mode.txt`, file SHA-256
540e9737…, read by `portable.read` and `modes.py:fixed`) holds `data` (int64, shape (2, 3, 2, 3218, 296): side,
order ∈ {'00','10','20'}, re/im, global tensor dof (a, b)) and `powers` (int8, (3218, 296)); the coefficient is
data · 2^powers. Lean parameter `CompressedArchive` with the C-order raw-byte digests of the two arrays
(f169facf…, 3a153acd…; computed from the pinned file by `tools/compressed_check.py`, log
`logs/compressed-check.log`, which also replays `portable.py:traces` and the re-indexing below).

The global coefficients c(a, b) are re-indexed to a stream vector `xc` with `coefAt xc a b = c(a, b)` on every
unconstrained dof (`coefAt_xc`), so the compressed stream is `trialPsi xc` and `StreamHyp` is `trial_streamHyp`;
no new analysis. Where the archive satisfies the stored trace pattern (`portable.py:traces`: zero on the
constrained dofs, row 0 constant on b ≡ 0 mod 6), `trialPsi xc` is the full tensor sum the programs evaluate.
-/

noncomputable section
namespace Karman.Wake
namespace Compressed
open TrialData TrialStream

/-- Little-endian bytes of a two's-complement integer of `n` bytes. -/
def leInt (n : ℕ) (v : ℤ) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat ((Int.toNat (v % 2 ^ (8 * n)) / 256 ^ i) % 256)

/-- C-order bytes of the `data` array (int64). -/
def encodeData (d : Fin 2 → Fin 3 → Fin 2 → ℕ → ℕ → ℤ) : ByteArray :=
  ⟨((List.finRange 2).flatMap fun s => (List.finRange 3).flatMap fun o => (List.finRange 2).flatMap fun c =>
    (List.range 3218).flatMap fun a => (List.range 296).flatMap fun b => leInt 8 (d s o c a b)).toArray⟩

/-- C-order bytes of the `powers` array (int8). -/
def encodePowers (p : ℕ → ℕ → ℤ) : ByteArray :=
  ⟨((List.range 3218).flatMap fun a => (List.range 296).flatMap fun b => leInt 1 (p a b)).toArray⟩

#guard leInt 8 (-1) = List.replicate 8 255
#guard leInt 8 258 = [2, 1, 0, 0, 0, 0, 0, 0]
#guard leInt 1 (-7) = [249]
#guard leInt 1 (-39) = [217]
#guard leInt 1 (-7) ≠ [7]

/-- The compressed archive, pinned by the raw-array digests of the pinned `modeC.npz`. -/
structure CompressedArchive where
  data : Fin 2 → Fin 3 → Fin 2 → ℕ → ℕ → ℤ
  powers : ℕ → ℕ → ℤ
  pinnedData : Sha256.hex (encodeData data) =
    "f169facf1fa63057e16cdadf8c6317557558093a4362afd8604aa71bc71e0159"
  pinnedPowers : Sha256.hex (encodePowers powers) =
    "3a153acd5f4eab83b71162f30d767b77bb3eb8a00f3d4dbbcd0e3d89630f58b4"

/-- The coefficient c(a, b) = data · 2^powers of side `s`, order `o`. -/
def CompressedArchive.coeff (C : CompressedArchive) (s : Fin 2) (o : Fin 3) (a b : ℕ) : ℂ :=
  ⟨(C.data s o 0 a b : ℝ) * (2 : ℝ) ^ C.powers a b, (C.data s o 1 a b : ℝ) * (2 : ℝ) ^ C.powers a b⟩

/-- The inverse of `dofIdx` on stream indices: n = 0 is the wall dof (0, 0). -/
def unIdx (n : ℕ) : ℕ × ℕ :=
  if n = 0 then (0, 0) else (2 + (n - 1) / 294, if (n - 1) % 294 = 0 then 0 else (n - 1) % 294 + 1)

/-- The stream vector of a global coefficient array. -/
def xc (c : ℕ → ℕ → ℂ) (n : ℕ) : ℂ := c (unIdx n).1 (unIdx n).2

theorem unIdx_dofIdx {a b : ℕ} (ha : 2 ≤ a) (hb : b ≠ 1) (hb' : b < 296) (hb'' : b ≠ 295) :
    unIdx (dofIdx a b) = (a, b) := by
  unfold unIdx dofIdx
  by_cases h0 : b = 0
  · subst h0
    simp only [if_true, add_zero]
    rw [if_neg (by omega)]
    ext <;> simp <;> omega
  · rw [if_neg h0, if_neg (by omega)]
    have hq : (1 + (a - 2) * 294 + (b - 1) - 1) / 294 = a - 2 := by omega
    have hr : (1 + (a - 2) * 294 + (b - 1) - 1) % 294 = b - 1 := by omega
    rw [hq, hr, if_neg (by omega)]
    ext <;> simp <;> omega

/-- On every unconstrained dof the stream vector returns the array's coefficient; on the wall dofs it
returns c(0, 0). -/
theorem coefAt_xc (c : ℕ → ℕ → ℂ) (a b : ℕ) (hb : b < 296) :
    coefAt (xc c) a b =
      if a = 0 ∧ b % 6 = 0 then c 0 0
      else if a = 0 ∨ a = 1 ∨ a = 3216 ∨ a = 3217 ∨ b = 1 ∨ b = 295 then 0 else c a b := by
  unfold coefAt dofNum
  split_ifs with h1 h2
  · simp [xc, unIdx]
  · rfl
  · have ha : 2 ≤ a := by omega
    have hb1 : b ≠ 1 := by tauto
    have hb2 : b ≠ 295 := by tauto
    simp [xc, unIdx_dofIdx ha hb1 hb hb2]

/-- The compressed trial field C₀ s o as an element of V_κ(rotKappa 1). -/
def compressedV (C : CompressedArchive) (s o : ℕ) : VK.E₁ :=
  if h : s < 2 ∧ o < 3 then
    VK.toVκ (rotKappa 1)
      (streamField (trialPsi (xc (C.coeff ⟨s, h.1⟩ ⟨o, h.2⟩))) (xc (C.coeff ⟨s, h.1⟩ ⟨o, h.2⟩) 0)
        ξL (trial_streamHyp _) (rotKappa 1))
  else 0

/-- `C₀ l j` in the indexing of `cylinder_wake` (orders j = 0, 1, 3 are the archive's orders 0, 1, 2). -/
def C0 (C : CompressedArchive) (l j : ℕ) : VK.E₁ :=
  compressedV C l (if j = 3 then 2 else j)

end Compressed
end Karman.Wake

#print axioms Karman.Wake.Compressed.coefAt_xc
#print axioms Karman.Wake.Compressed.C0
