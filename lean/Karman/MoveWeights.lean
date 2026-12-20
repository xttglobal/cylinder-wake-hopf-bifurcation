import Karman.TrialFields
import Karman.JetData
import Karman.StreamNorm

/-!
# The moving weights W[0], W[1], W[2], W[6], W[7], W[8] of the jet record as a certified comparison

`notes/lean/moving-weights-spec.md`, last two sections. `jet.py:weights` (fb00dd7, lines 73–112), on the joint run
(`jetC`), forms per strip [x, y] = [bx i, bx (i+1)] and angular cell [θk c, θk (c+1)] (the jetCu knots, which are
`TrialStream.bx`, `TrialStream.θk`):
* `u` = Σ_{j<6} (cell sup of the flat velocity √(|ψ_ξ|² + |ψ_θ|²) of the direct order stream j),
* `m` = Σ_{j<6} (cell L² mass of the same, in dξ dθ),
* `z`, `n` = e^{−x} · the same sums for the flat strain √(|e|² + |g|²) of the adjoint order streams, with
  e = 2(ψ_ξθ − ψ_θ), g = ψ_θθ − ψ_ξξ + 2ψ_ξ (`fe.hh:133–134`),
(every order with coefficient 1, `Q(1) if joint`), and with c = (y − x)y/2:
* W[0]² = Σ_{x ≤ log 1600} c·max_cells u², W[1]² = Σ_{x ≤ log 1600} c·max_cells z²,
* W[2] = Σ_{x ≤ log 1600} √c·(Σ_cells min(u·n, z·m)²)^{1/2},
* W[6]² = Σ_{y ≥ log 1600} Σ_cells m², W[7]² = Σ_{y ≥ log 1600} Σ_cells n², W[8] = Σ_{y ≥ log 1600} Σ_cells m·n.
`compare` (jet.py:58–60) asserts W[k] ≤ d['weights'][k] = `JetData.stored k`.

Here every per-cell quantity is the TRUE one of the Lean order stream (`trialPsi` of the archive's coefficients), in
ℝ≥0∞, on the open cell (where the Lean stream is the program's cell polynomial, `trialPsi_cell`), with exact e^{−x}
and exact log 1600. The program's W[k] encloses `progW k` from above (interval cell sups, directed rounding, upper
enclosures of e^{−x}; its strip sets x ≤ U, y ≥ L with L ≤ log 1600 ≤ U contain the exact ones), so
`MoveWeightsCertified` is the comparison the program makes, on the Lean objects: a (b) premise, ledger rows J0–J1,
record `proof/test-jet.txt`.
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real
open scoped ENNReal
open Karman.Wake TrialStream

/-! ## Flat quantities of a stream -/

/-- Second flat derivative `∂_a ∂_b Ψ` (zero where `fderiv` does not exist). -/
def d2 (Ψ : ℂ → ℂ) (a b : ℂ) (w : ℂ) : ℂ := fderiv ℝ (fun w => fderiv ℝ Ψ w b) w a

/-- Flat velocity modulus √(|Ψ_ξ|² + |Ψ_θ|²) (`std::norm` of `d.x`, `d.t`, `columns.hh:41`). -/
def flatVel (Ψ : ℂ → ℂ) (w : ℂ) : ℝ := Real.sqrt (‖dξ Ψ w‖ ^ 2 + ‖dθ Ψ w‖ ^ 2)

/-- `e = 2(Ψ_ξθ − Ψ_θ)` (`fe.hh:133`). -/
def strainE (Ψ : ℂ → ℂ) (w : ℂ) : ℂ := 2 * (d2 Ψ 1 Complex.I w - dθ Ψ w)

/-- `g = Ψ_θθ − Ψ_ξξ + 2Ψ_ξ` (`fe.hh:134`). -/
def strainG (Ψ : ℂ → ℂ) (w : ℂ) : ℂ := d2 Ψ Complex.I Complex.I w - d2 Ψ 1 1 w + 2 * dξ Ψ w

/-- Flat strain modulus √(|e|² + |g|²) (`columns.hh:42`, adjoint side). -/
def flatStrain (Ψ : ℂ → ℂ) (w : ℂ) : ℝ := Real.sqrt (‖strainE Ψ w‖ ^ 2 + ‖strainG Ψ w‖ ^ 2)

/-! ## Cells -/

/-- The open flat cell (bx i, bx (i+1)) × (θk c, θk (c+1)) as a set of w = ξ + iθ. -/
def cell (i c : ℕ) : Set ℂ :=
  Complex.re ⁻¹' Ioo (bx i) (bx (i + 1)) ∩ Complex.im ⁻¹' Ioo (θk c) (θk (c + 1))

/-- Cell sup of a nonnegative flat quantity, in ℝ≥0∞. -/
def cellSup (f : ℂ → ℝ) (i c : ℕ) : ℝ≥0∞ := ⨆ w ∈ cell i c, ENNReal.ofReal (f w)

/-- Cell L² mass (∫_cell f² dξ dθ)^{1/2}, in ℝ≥0∞. -/
def cellMass (f : ℂ → ℝ) (i c : ℕ) : ℝ≥0∞ :=
  (∫⁻ w in cell i c, ENNReal.ofReal (f w) ^ 2) ^ (1 / 2 : ℝ)

/-! ## The program's sums on the Lean order streams -/

/-- The order stream `V k j` of the archive (its log-polar stream). -/
def psi (A : TrialData.TrialArchive) (k : Fin 2) (j : Fin 6) : ℂ → ℂ := trialPsi (A.coeff k j)

/-- `u` (direct sup), `m` (direct mass), `z` (adjoint strain sup·e^{−x}), `n` (adjoint strain mass·e^{−x}). -/
def uC (A : TrialData.TrialArchive) (i c : ℕ) : ℝ≥0∞ := ∑ j : Fin 6, cellSup (flatVel (psi A 0 j)) i c
def mC (A : TrialData.TrialArchive) (i c : ℕ) : ℝ≥0∞ := ∑ j : Fin 6, cellMass (flatVel (psi A 0 j)) i c
def zC (A : TrialData.TrialArchive) (i c : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-bx i)) * ∑ j : Fin 6, cellSup (flatStrain (psi A 1 j)) i c
def nC (A : TrialData.TrialArchive) (i c : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-bx i)) * ∑ j : Fin 6, cellMass (flatStrain (psi A 1 j)) i c

/-- c = (y − x)y/2 of strip i. -/
def stripC (i : ℕ) : ℝ := (bx (i + 1) - bx i) * bx (i + 1) / 2

/-- Strips counted in D (x ≤ log 1600) and in O (y ≥ log 1600). -/
def innerStrips : Finset ℕ := (Finset.range 536).filter fun i => bx i ≤ Real.log 1600
def outerStrips : Finset ℕ := (Finset.range 536).filter fun i => Real.log 1600 ≤ bx (i + 1)

/-- max over the 49 cells of a strip. -/
def cellMax (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := (Finset.range 49).sup f

/-- W[0]², W[1]² (before the root), W[2], W[6]², W[7]², W[8] of `jet.py:weights` on the true cell quantities. -/
def progW0sq (A : TrialData.TrialArchive) : ℝ≥0∞ :=
  ∑ i ∈ innerStrips, ENNReal.ofReal (stripC i) * cellMax (uC A i) ^ 2
def progW1sq (A : TrialData.TrialArchive) : ℝ≥0∞ :=
  ∑ i ∈ innerStrips, ENNReal.ofReal (stripC i) * cellMax (zC A i) ^ 2
def progW2 (A : TrialData.TrialArchive) : ℝ≥0∞ :=
  ∑ i ∈ innerStrips, ENNReal.ofReal (Real.sqrt (stripC i)) *
    (∑ c ∈ Finset.range 49, min (uC A i c * nC A i c) (zC A i c * mC A i c) ^ 2) ^ (1 / 2 : ℝ)
def progW6sq (A : TrialData.TrialArchive) : ℝ≥0∞ :=
  ∑ i ∈ outerStrips, ∑ c ∈ Finset.range 49, mC A i c ^ 2
def progW7sq (A : TrialData.TrialArchive) : ℝ≥0∞ :=
  ∑ i ∈ outerStrips, ∑ c ∈ Finset.range 49, nC A i c ^ 2
def progW8 (A : TrialData.TrialArchive) : ℝ≥0∞ :=
  ∑ i ∈ outerStrips, ∑ c ∈ Finset.range 49, mC A i c * nC A i c

/-- **The (b) premise of the six move_pair slots.** `jet.py:compare` (lines 58–60) on the joint run: W[k] ≤
`d['weights'][k]` for k = 0, 1, 2, 6, 7, 8, with W[k] the true quantity of the Lean order streams. Squares where the
program takes a root (`jet.py:111`: roots for k ∈ {0,1,4,5,6,7}). -/
def MoveWeightsCertified (A : TrialData.TrialArchive) : Prop :=
  progW0sq A ≤ ENNReal.ofReal (JetData.stored 0) ^ 2 ∧
  progW1sq A ≤ ENNReal.ofReal (JetData.stored 1) ^ 2 ∧
  progW2 A ≤ ENNReal.ofReal (JetData.stored 2) ∧
  progW6sq A ≤ ENNReal.ofReal (JetData.stored 6) ^ 2 ∧
  progW7sq A ≤ ENNReal.ofReal (JetData.stored 7) ^ 2 ∧
  progW8 A ≤ ENNReal.ofReal (JetData.stored 8)

/-! ## Elementary facts used by the bridge -/

/-- `stored k ≤ weight k = chainSw k` (the chain's guard 1.0000001), for the six slot weights. -/
theorem stored_le_weight (k : ℕ) (hk : 0 ≤ JetData.stored k) : JetData.stored k ≤ JetData.weight k := by
  have h1 : (1 : ℝ) ≤ JetData.up := by rw [JetData.up]; norm_num
  have e : JetData.weight k = JetData.stored k * JetData.up := rfl
  rw [e]
  exact le_mul_of_one_le_right hk h1

/-- The cell sup bounds the quantity at every point of the cell. -/
theorem le_cellSup {f : ℂ → ℝ} {i c : ℕ} {w : ℂ} (hw : w ∈ cell i c) :
    ENNReal.ofReal (f w) ≤ cellSup f i c :=
  le_iSup₂_of_le (f := fun w (_ : w ∈ cell i c) => ENNReal.ofReal (f w)) w hw le_rfl

theorem le_cellMax (f : ℕ → ℝ≥0∞) {c : ℕ} (hc : c < 49) : f c ≤ cellMax f :=
  Finset.le_sup (f := f) (Finset.mem_range.2 hc)

end Karman.Wake.MoveW
