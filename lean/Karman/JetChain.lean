import Karman.WideRes
import Karman.WideBins
import Karman.WideFeatures
import Karman.RotationData
import Karman.JetColumns

/-!
# The jet comparisons of `proof/chain.py` as one certified-computation premise

Source: `../karman/rigour/certificates/oscillation/proof/chain.py`, function `jet`, lines 22–76
(karman commit fb00dd7, record `proof/chain.txt` lines 1–6). Every definition below is the
program's quantity on the stored data of `JetData` (`runs/jetC_data.npz`), cited by line.
The program works in exact rationals (`fractions.Fraction`); a sum of guarded terms is written
here as the guarded sum, which is the same rational.

* `JetChainCertified` is the conjunction of the comparisons the program asserts there.
* `JetSigns` is the nonnegativity of five sums of stored numbers. The program does not assert
  it (the stored numbers are norms and norm bounds); the comparisons with Lean's smaller guard
  1.00000001 need it.
* `jet_chain` derives Main's premises hLow, hDegree, hCol, hTotal and hScalar from the two,
  with the free binders replaced by the program's witnesses and `cκ` by `massScale`.
-/

noncomputable section
namespace Karman.Wake

open JetData Finset

/-- The program's guard `F('1.0000001')`, chain.py:25. Here `up` of `JetData`. -/
theorem chain_guard : up = 1.0000001 := rfl

/-- `full[j]`, chain.py:31. -/
def chainFull (k j : ℕ) : ℝ := (vv k j + dv k j) * 1.0000001

/-- `v[k] = sum(full)`, chain.py:32. -/
def chainV (k : ℕ) : ℝ := ∑ j ∈ range 6, chainFull k j

/-- `low[k]`, chain.py:33. -/
def chainLow (k : ℕ) : ℝ := (vv k 0 - dv k 0) / 1.0000001 - chainFull k 1 - chainFull k 3

/-- `pos`, chain.py:34. -/
def chainPos (k : ℕ) : ℝ := chainFull k 2 + chainFull k 4 + chainFull k 5

/-- `r[k]`, chain.py:37. -/
def chainR (k : ℕ) : ℝ := ∑ i ∈ range 13, (rr k i + dr k i) * 1.0000001

/-- `ref[k]`, chain.py:38: the stresses with no power of the second variable
(`stresses` of jetcheck.py:9–10 is the order of `degree`). -/
def chainRef (k : ℕ) : ℝ :=
  ∑ i ∈ range 13, if (degree i).2 = 0 then (rr k i + dr k i) * 1.0000001 else 0

/-- One term of `fees`, chain.py:44–45. -/
def chainFee (k i j : ℕ) : ℝ :=
  1.0000001 * (rr k i * dv (1 - k) j + dr k i * (vv (1 - k) j + dv (1 - k) j) +
    1e-8 * rr k i * vv (1 - k) j) + 1e-135

/-- `pairing.norm`, tools/pairing.py:20–22: `(1 + isqrt ⌊(x² + y²)·10⁵⁰⌋) / 10²⁵`. -/
def chainNorm (w : ℂ) : ℝ :=
  (1 + (Nat.sqrt ⌊(w.re * w.re + w.im * w.im) * 10 ^ 50⌋₊ : ℝ)) / 10 ^ 25

/-- `rest`, chain.py:39–47: the fees plus the rounded norms of every grouped coefficient
except the leading one `(0, 1)`. The keys of `coeff` are the bidegree sums `binOf` of the
cells, and `coeff` sums the pairing entries of each key, which is `grouped`. -/
def chainRest (k : ℕ) : ℝ :=
  (∑ i ∈ range 13, ∑ j ∈ range 6, chainFee k i j) +
    ∑ b ∈ (cells.image binOf).erase (0, 1), chainNorm (grouped (pairing k) b)

/-- `K = root(rat(kap))[0]`, chain.py:52, with `root` of proof/rotate.py:5–9
(`isqrt(int(x·2³⁰⁰)) / 2¹⁵⁰`). The stored `kap` is `rotKappa 1` (RotationData.lean). -/
def chainK : ℝ := (Nat.sqrt ⌊rotKappa 1 * 2 ^ 300⌋₊ : ℝ) / 2 ^ 150

/-! The perturbation rows, chain.py:54–76. `l = LC` (`closing.LC = 23.465` as a binary64,
asserted equal to the stored `lam` at chain.py:53), `T = T0` (`closing.T = .00125`),
`R = 5.1e-9` (chain.py:54), `J = .000025` for radius .014 and `.000010` for radius 0
(chain.py:61). -/

/-- Frozen rows (chain.py:62–66): `A = l·1e-7`, `O = l·2e-6`, `u = A w0 + O w6 + J w4`. -/
def chainFrozenU (J : ℝ) : ℝ := LC * 1e-7 * weight 0 + LC * 2e-6 * weight 6 + J * weight 4

/-- `z = (A w1 + O w7 + J v1) / K`, chain.py:65. -/
def chainFrozenZ (J : ℝ) : ℝ :=
  (LC * 1e-7 * weight 1 + LC * 2e-6 * weight 7 + J * chainV 1) / chainK

/-- `y = A w2 + O w8 + J w3`, chain.py:66. -/
def chainFrozenY (J : ℝ) : ℝ := LC * 1e-7 * weight 2 + LC * 2e-6 * weight 8 + J * weight 3

/-- Affine rows (chain.py:67–71): `A = l(2e-7 + h·2e-5)`, `O = l(2e-6 + h·1e-4) + J`,
`u = A w0 + O w4`. -/
def chainAffineU (h J : ℝ) : ℝ :=
  LC * (2e-7 + h * 2e-5) * weight 0 + (LC * (2e-6 + h * 1e-4) + J) * weight 4

/-- `z = (A w1 + O v1) / K`, chain.py:70. -/
def chainAffineZ (h J : ℝ) : ℝ :=
  (LC * (2e-7 + h * 2e-5) * weight 1 + (LC * (2e-6 + h * 1e-4) + J) * chainV 1) / chainK

/-- `y = A w2 + O w3`, chain.py:71. -/
def chainAffineY (h J : ℝ) : ℝ :=
  LC * (2e-7 + h * 2e-5) * weight 2 + (LC * (2e-6 + h * 1e-4) + J) * weight 3

/-- `perturb[0] = (u + R v[0])·guard`, chain.py:72. -/
def chainPerturbU (u : ℝ) : ℝ := (u + 5.1e-9 * chainV 0) * 1.0000001

/-- `perturb[1] = (z + R v[1])·guard`, chain.py:72. -/
def chainPerturbZ (z : ℝ) : ℝ := (z + 5.1e-9 * chainV 1) * 1.0000001

/-- `reference[k] = (ref[k] + perturb[k] + T w[k+4] / K)·guard / low[k]`, chain.py:73. -/
def chainReference (k : ℕ) (p : ℝ) : ℝ :=
  (chainRef k + p + T0 * weight (k + 4) / chainK) * 1.0000001 / chainLow k

/-- `totals[k] = (r[k] + perturb[k])·guard`, chain.py:74. -/
def chainTotal (k : ℕ) (p : ℝ) : ℝ := (chainR k + p) * 1.0000001

/-- The third total `(y + R v[0] v[1])` before its guard, chain.py:74. -/
def chainScalar (y : ℝ) : ℝ := y + 5.1e-9 * chainV 0 * chainV 1

/-- `caps(reference, ('.0128', '.0054')); caps(totals, limits)`, chain.py:76, for one row. -/
def chainRow (u z y c₀ c₁ c₂ : ℝ) : Prop :=
  (0 < chainReference 0 (chainPerturbU u) ∧ chainReference 0 (chainPerturbU u) < 0.0128) ∧
  (0 < chainReference 1 (chainPerturbZ z) ∧ chainReference 1 (chainPerturbZ z) < 0.0054) ∧
  (0 < chainTotal 0 (chainPerturbU u) ∧ chainTotal 0 (chainPerturbU u) < c₀) ∧
  (0 < chainTotal 1 (chainPerturbZ z) ∧ chainTotal 1 (chainPerturbZ z) < c₁) ∧
  (0 < chainScalar y * 1.0000001 ∧ chainScalar y * 1.0000001 < c₂)

/-! ## The witnesses of Main's free binders -/

/-- `w[4]`, the weight in `T*w[k+4]/K` for k = 0 (chain.py:73). -/
def chainWeightU : ℝ := weight 4
/-- `w[5]`, the weight in `T*w[k+4]/K` for k = 1 (chain.py:73). -/
def chainWeightZ : ℝ := weight 5
/-- Frozen row, radius 0 (chain.py:59), `perturb[0]`. -/
def chainDReal : ℝ := chainPerturbU (chainFrozenU 0.000010)
/-- Frozen row, radius 0, `perturb[1]`. -/
def chainEReal : ℝ := chainPerturbZ (chainFrozenZ 0.000010)
/-- Frozen row, radius 0, third total before its guard. -/
def chainFReal : ℝ := chainScalar (chainFrozenY 0.000010)
/-- Frozen row, radius .014 (chain.py:58), `perturb[0]`. -/
def chainDFrozen : ℝ := chainPerturbU (chainFrozenU 0.000025)
/-- Frozen row, radius .014, `perturb[1]`. -/
def chainEFrozen : ℝ := chainPerturbZ (chainFrozenZ 0.000025)
/-- Frozen row, radius .014, third total before its guard. -/
def chainFFrozen : ℝ := chainScalar (chainFrozenY 0.000025)
/-- `w = [exact(x)*guard for x in d['weights']]`, chain.py:26; this is `weight`. -/
def chainSw : ℕ → ℝ := weight

/-! ## The premise -/

/-- The comparisons asserted by `jet` in chain.py:22–76. Not included: `exact(d['lam'])==l`
(chain.py:53; the rows here use `LC` itself) and the calls after line 76, which are other
checks. -/
def JetChainCertified : Prop :=
  -- chain.py:27, caps(w[:3], ('12.7','1.27','.034'))
  ((0 < weight 0 ∧ weight 0 < 12.7) ∧ (0 < weight 1 ∧ weight 1 < 1.27) ∧
    (0 < weight 2 ∧ weight 2 < 0.034)) ∧
  -- chain.py:28, caps(w[6:], ('3.2e-6','9e-6','1.1e-12'))
  ((0 < weight 6 ∧ weight 6 < 3.2e-6) ∧ (0 < weight 7 ∧ weight 7 < 9e-6) ∧
    (0 < weight 8 ∧ weight 8 < 1.1e-12)) ∧
  -- chain.py:35, low[k] > .98 and pos < low[k]·.99, and pos < .0036 for k = 0
  (∀ k ≤ 1, 0.98 < chainLow k ∧ chainPos k < chainLow k * 0.99) ∧ chainPos 0 < 0.0036 ∧
  -- chain.py:49, A > 1.67e-5 for P and B (A = Re of the (0,1) coefficient)
  (1.67e-5 < directLead.re ∧ 1.67e-5 < adjointLead.re) ∧
  -- chain.py:50, for P: A² + B² < 1.68e-5² and rest < 3.7e-7
  (directLead.re * directLead.re + directLead.im * directLead.im < 1.68e-5 ^ 2 ∧
    chainRest 0 < 3.7e-7) ∧
  -- chain.py:53, K > .186
  0.186 < chainK ∧
  -- chain.py:56–59 with 76: the four rows
  chainRow (chainAffineU 0.014 0.000025) (chainAffineZ 0.014 0.000025)
    (chainAffineY 0.014 0.000025) 0.000410 0.000760 3.31e-6 ∧
  chainRow (chainAffineU 0 0.000010) (chainAffineZ 0 0.000010)
    (chainAffineY 0 0.000010) 0.000236 0.000457 1.76e-6 ∧
  chainRow (chainFrozenU 0.000025) (chainFrozenZ 0.000025)
    (chainFrozenY 0.000025) 0.000149 0.000270 7.9e-7 ∧
  chainRow (chainFrozenU 0.000010) (chainFrozenZ 0.000010)
    (chainFrozenY 0.000010) 0.000121 0.000189 3.7e-7

/-- Nonnegativity of five sums of stored numbers (sign digits of the stored words; not
asserted by chain.py). -/
def JetSigns : Prop :=
  (∀ k ≤ 1, 0 ≤ (vv k 1 + dv k 1) + (vv k 3 + dv k 3) ∧
    0 ≤ ∑ i ∈ range 13, (if (degree i).2 = 0 then rr k i + dr k i else 0) ∧
    0 ≤ ∑ i ∈ range 13, (rr k i + dr k i)) ∧
  0 ≤ weight 4 ∧ 0 ≤ weight 5

/-! ## From the program's guard to Lean's -/

theorem sum_ite_mul (f : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] (c : ℝ) :
    (∑ i ∈ range 13, if p i then f i * c else 0) = (∑ i ∈ range 13, if p i then f i else 0) * c := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem chainK_pos (h : 0.186 < chainK) : 0 < chainK := lt_trans (by norm_num) h

theorem chainK_le : chainK ≤ massScale := by
  have hk : (0 : ℝ) ≤ rotKappa 1 * 2 ^ 300 := by norm_num [rotKappa]
  have h0 : (0 : ℝ) ≤ chainK := by unfold chainK; positivity
  have hs : ((Nat.sqrt ⌊rotKappa 1 * 2 ^ 300⌋₊ : ℕ) : ℝ) ^ 2 ≤ rotKappa 1 * 2 ^ 300 := by
    have h1 := Nat.sqrt_le' ⌊rotKappa 1 * 2 ^ 300⌋₊
    have h2 : ((Nat.sqrt ⌊rotKappa 1 * 2 ^ 300⌋₊ ^ 2 : ℕ) : ℝ) ≤ (⌊rotKappa 1 * 2 ^ 300⌋₊ : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    exact h2.trans (Nat.floor_le hk)
  have hsq : chainK ^ 2 ≤ rotKappa 1 := by
    unfold chainK
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ rotKappa 1 * 2 ^ 300 := hs
      _ = rotKappa 1 * (2 ^ 150) ^ 2 := by rw [← pow_mul]
  unfold massScale
  calc chainK = Real.sqrt (chainK ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (rotKappa 1) := Real.sqrt_le_sqrt hsq

theorem low_check (k : ℕ) (hs : 0 ≤ (vv k 1 + dv k 1) + (vv k 3 + dv k 3))
    (hl : 0.98 < chainLow k) :
    chainLow k ≤ checkLow k ∧ 0.98 * 1.00000001 < checkLow k := by
  unfold chainLow chainFull at hl ⊢
  unfold checkLow checkBase checkV
  set X := vv k 0 - dv k 0
  set s := (vv k 1 + dv k 1) + (vv k 3 + dv k 3)
  have e1 : X / 1.0000001 - (vv k 1 + dv k 1) * 1.0000001 - (vv k 3 + dv k 3) * 1.0000001 =
      X * (10000000 / 10000001) - s * (10000001 / 10000000) := by simp only [s]; norm_num; ring
  have e2 : X / 1.00000001 - ((vv k 1 + dv k 1) * 1.00000001 + (vv k 3 + dv k 3) * 1.00000001) =
      X * (100000000 / 100000001) - s * (100000001 / 100000000) := by simp only [s]; norm_num; ring
  rw [e1] at hl ⊢
  rw [e2]
  norm_num
  constructor <;> nlinarith

theorem degree_check (k : ℕ) (hl : 0 < checkLow k) (hlow : chainLow k ≤ checkLow k)
    (h : chainPos k < chainLow k * 0.99) :
    checkV k 2 + checkV k 4 + checkV k 5 < checkLow k * 0.99 := by
  unfold chainPos chainFull at h
  unfold checkV
  rcases le_or_gt 0 ((vv k 2 + dv k 2) + (vv k 4 + dv k 4) + (vv k 5 + dv k 5)) with hp | hp
  · linarith
  · linarith

theorem col_check (k : ℕ) (p m : ℝ) (cap : ℝ)
    (hS : 0 ≤ ∑ i ∈ range 13, (if (degree i).2 = 0 then rr k i + dr k i else 0))
    (hm : m ≤ T0 * weight (k + 4) / chainK) (hpos : 0 < chainLow k)
    (hlow : chainLow k ≤ checkLow k)
    (h0 : 0 < chainReference k p) (h : chainReference k p < cap) :
    refCheck k p m < cap := by
  unfold chainReference chainRef at h0 h
  unfold refCheck checkR
  rw [sum_ite_mul (fun i => rr k i + dr k i)] at h0 h ⊢
  set S := ∑ i ∈ range 13, (if (degree i).2 = 0 then rr k i + dr k i else 0)
  set NP := S * 1.0000001 + p + T0 * weight (k + 4) / chainK
  have hN : S * 1.00000001 + p + m ≤ NP := by simp only [NP]; linarith
  have hNP : 0 < NP := by
    by_contra hc
    push Not at hc
    have : NP * 1.0000001 / chainLow k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    linarith
  have hC : 0 < checkLow k := lt_of_lt_of_le hpos hlow
  have h1 : (S * 1.00000001 + p + m) / checkLow k ≤ NP / chainLow k :=
    (div_le_div_of_nonneg_right hN hC.le).trans (div_le_div_of_nonneg_left hNP.le hpos hlow)
  have h2 : 0 ≤ NP / chainLow k := div_nonneg hNP.le hpos.le
  have h3 : NP * 1.0000001 / chainLow k = NP / chainLow k * 1.0000001 := by ring
  rw [h3] at h
  calc (S * 1.00000001 + p + m) / checkLow k * 1.00000001 * 1.00000001
      = (S * 1.00000001 + p + m) / checkLow k * (1.00000001 * 1.00000001) := by ring
    _ ≤ NP / chainLow k * (1.00000001 * 1.00000001) :=
        mul_le_mul_of_nonneg_right h1 (by norm_num)
    _ ≤ NP / chainLow k * 1.0000001 := mul_le_mul_of_nonneg_left (by norm_num) h2
    _ < cap := h

theorem total_check (k : ℕ) (p cap : ℝ) (hS : 0 ≤ ∑ i ∈ range 13, (rr k i + dr k i))
    (h0 : 0 < chainTotal k p) (h : chainTotal k p < cap) : totalCheck k p < cap := by
  unfold chainTotal chainR at h0 h
  unfold totalCheck checkR
  rw [← Finset.sum_mul] at h0 h ⊢
  linarith

theorem scalar_check (f cap : ℝ) (h0 : 0 < f * 1.0000001) (h : f * 1.0000001 < cap) :
    f * 1.00000001 < cap := by linarith

theorem weight_term (k : ℕ) (hw : 0 ≤ weight (k + 4)) (hK : 0.186 < chainK) :
    T0 * weight (k + 4) / massScale ≤ T0 * weight (k + 4) / chainK :=
  div_le_div_of_nonneg_left (mul_nonneg (by norm_num [T0]) hw) (chainK_pos hK) chainK_le

/-! ## Main's premises from the program's comparisons -/

/-- Main's hLow, hDegree, hCol, hTotal and hScalar (Main.lean, `cylinder_wake`), copied with
the free binders replaced by the program's witnesses and `cκ` by `massScale`, follow from the
program's comparisons and the five sign facts. -/
theorem jet_chain (hs : JetSigns) (h : JetChainCertified) :
    (∀ k ≤ 1, 0.98 * 1.00000001 < checkLow k) ∧
    (∀ k ≤ 1, checkV k 2 + checkV k 4 + checkV k 5 < checkLow k * 0.99) ∧
    ((refCheck 0 chainDReal (T0*chainWeightU/massScale) < 0.0128 ∧
        refCheck 1 chainEReal (T0*chainWeightZ/massScale) < 0.0054) ∧
      (refCheck 0 chainDFrozen (T0*chainWeightU/massScale) < 0.0128 ∧
        refCheck 1 chainEFrozen (T0*chainWeightZ/massScale) < 0.0054)) ∧
    ((totalCheck 0 chainDReal < 0.000121 ∧ totalCheck 1 chainEReal < 0.000189) ∧
      (totalCheck 0 chainDFrozen < 0.000149 ∧ totalCheck 1 chainEFrozen < 0.000270)) ∧
    (chainFReal * 1.00000001 < 0.00000037 ∧ chainFFrozen * 1.00000001 < 0.00000079) := by
  obtain ⟨hsk, hw4, hw5⟩ := hs
  obtain ⟨-, -, hlp, -, -, -, hK, -, -, hF, hR⟩ := h
  have low (k : ℕ) (hk : k ≤ 1) := low_check k (hsk k hk).1 (hlp k hk).1
  have lowpos (k : ℕ) (hk : k ≤ 1) : 0 < chainLow k := lt_trans (by norm_num) (hlp k hk).1
  have col (k : ℕ) (hk : k ≤ 1) (p cap : ℝ) (hw : 0 ≤ weight (k + 4))
      (h0 : 0 < chainReference k p) (h : chainReference k p < cap) :=
    col_check k p _ cap (hsk k hk).2.1 (weight_term k hw hK) (lowpos k hk) (low k hk).1 h0 h
  have tot (k : ℕ) (hk : k ≤ 1) (p cap : ℝ) (h0 : 0 < chainTotal k p)
      (h : chainTotal k p < cap) := total_check k p cap (hsk k hk).2.2 h0 h
  obtain ⟨⟨fr0, fr1⟩, ⟨fz0, fz1⟩, ⟨ft0, ft1⟩, ⟨fu0, fu1⟩, ⟨fy0, fy1⟩⟩ := hF
  obtain ⟨⟨rr0, rr1⟩, ⟨rz0, rz1⟩, ⟨rt0, rt1⟩, ⟨ru0, ru1⟩, ⟨ry0, ry1⟩⟩ := hR
  refine ⟨fun k hk => (low k hk).2,
    fun k hk => degree_check k (lt_trans (by norm_num) (low k hk).2) (low k hk).1 (hlp k hk).2,
    ⟨⟨col 0 (by norm_num) _ _ hw4 rr0 rr1, col 1 le_rfl _ _ hw5 rz0 rz1⟩,
      ⟨col 0 (by norm_num) _ _ hw4 fr0 fr1, col 1 le_rfl _ _ hw5 fz0 fz1⟩⟩,
    ⟨⟨tot 0 (by norm_num) _ _ rt0 rt1, tot 1 le_rfl _ _ ru0 ru1⟩,
      ⟨tot 0 (by norm_num) _ _ ft0 ft1, tot 1 le_rfl _ _ fu0 fu1⟩⟩,
    scalar_check _ _ ry0 ry1, scalar_check _ _ fy0 fy1⟩

/-- Main's hA and hB are the program's assertion chain.py:49 as it stands. -/
theorem jet_chain_lead (h : JetChainCertified) :
    0.0000167 < directLead.re ∧ 0.0000167 < adjointLead.re := by
  obtain ⟨-, -, -, -, ⟨hA, hB⟩, -⟩ := h
  exact ⟨by linarith, by linarith⟩

#print axioms jet_chain
#print axioms jet_chain_lead

/-! ## hOther: what the program's `rest < 3.7e-7` gives -/

theorem norm_le_chainNorm (w : ℂ) : ‖w‖ ≤ chainNorm w := by
  set x := w.re * w.re + w.im * w.im
  have hx : 0 ≤ x := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hn : ‖w‖ = Real.sqrt x := by
    rw [Complex.norm_def, Complex.normSq_apply]
  set n := ⌊x * 10 ^ 50⌋₊
  have h1 : x * 10 ^ 50 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' n
  push_cast at h2
  have hpos : (0 : ℝ) < (1 + (Nat.sqrt n : ℝ)) / 10 ^ 25 := by positivity
  rw [hn, chainNorm, Real.sqrt_le_left hpos.le, div_pow, le_div_iff₀ (by positivity)]
  calc x * (10 ^ 25) ^ 2 = x * 10 ^ 50 := by ring
    _ ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by linarith
    _ = (1 + (Nat.sqrt n : ℝ)) ^ 2 := by ring

theorem bins_le_rest :
    ∑ b ∈ bins.erase (0, 1), ‖grouped (pairing 0) b‖ ≤
      ∑ b ∈ (cells.image binOf).erase (0, 1), chainNorm (grouped (pairing 0) b) := by
  have himg : cells.image binOf ⊆ bins := by decide +kernel
  have hsub : (cells.image binOf).erase (0, 1) ⊆ bins.erase (0, 1) :=
    Finset.erase_subset_erase _ himg
  rw [← Finset.sum_subset hsub ?_]
  · exact Finset.sum_le_sum fun b _ => norm_le_chainNorm _
  · intro b hb hnb
    have hn : b ∉ cells.image binOf := fun h => hnb (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hb).1, h⟩)
    have he : cells.filter (fun i => binOf i = b) = ∅ :=
      Finset.filter_false_of_mem fun i hi hib => hn (Finset.mem_image.2 ⟨i, hi, hib⟩)
    simp [grouped, he]

/-- The unguarded fee term of chain.py:44–45 for k = 0, which is that of `wideFee`. -/
def chainFeeCore (i j : ℕ) : ℝ :=
  rr 0 i * dv 1 j + dr 0 i * (vv 1 j + dv 1 j) + 1e-8 * rr 0 i * vv 1 j

theorem fees_le (hQ : 0 ≤ ∑ i ∈ range 13, ∑ j ∈ range 6, chainFeeCore i j) :
    ∑ i ∈ range 13, ∑ j ∈ range 6, wideFee i j ≤
      ∑ i ∈ range 13, ∑ j ∈ range 6, chainFee 0 i j := by
  have e1 (i j : ℕ) : wideFee i j = chainFeeCore i j * 1.00000001 + 1 / 10 ^ 140 := by
    unfold wideFee chainFeeCore; norm_num
  have e2 (i j : ℕ) : chainFee 0 i j = chainFeeCore i j * 1.0000001 + 1e-135 := by
    unfold chainFee chainFeeCore; simp only [Nat.sub_zero]; ring
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    ← Finset.sum_mul] at hQ ⊢
  norm_num
  linarith

/-- Main's hOther follows from the program's `rest` with Lean's outer factor 1.00000001²
and the sign of the fee sum. The program asserts only `chainRest 0 < 3.7e-7` (chain.py:50). -/
theorem other_check (hQ : 0 ≤ ∑ i ∈ range 13, ∑ j ∈ range 6, chainFeeCore i j)
    (h : chainRest 0 * 1.00000001 * 1.00000001 < 0.00000037) :
    checkOther wideFee < 0.00000037 := by
  have hb := bins_le_rest
  have hf := fees_le hQ
  unfold chainRest at h
  unfold checkOther
  linarith

#print axioms other_check

/-- The five sign facts follow from the verified jet comparisons (each stored sum bounds a
norm) and the sign digits of w[4], w[5] (`JetData.weight_four_nonneg`, `weight_five_nonneg`). -/
theorem jet_signs {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V : ℕ → ℕ → E) (em : E →ₗᵢ[ℂ] F) (rT : ℕ → ℕ → F) (h : JetCertified V em rT) :
    JetSigns := by
  obtain ⟨hr, hv, -, -⟩ := h
  refine ⟨fun k hk => ⟨?_, ?_, ?_⟩, weight_four_nonneg, weight_five_nonneg⟩
  · have h1 := (norm_nonneg _).trans (hv k hk 1 (by simp))
    have h3 := (norm_nonneg _).trans (hv k hk 3 (by simp))
    linarith
  · refine Finset.sum_nonneg fun i hi => ?_
    split_ifs
    · exact (norm_nonneg _).trans (hr k hk i hi)
    · exact le_rfl
  · exact Finset.sum_nonneg fun i hi => (norm_nonneg _).trans (hr k hk i hi)

#print axioms jet_signs

/-- Main's hWeights with `sw = weight`: the stored w[0:3], w[6:9] (with the program's
guard) after Lean's second inflation, on the decoded words (ratios to the caps ≤ .9951). -/
theorem chain_weights :
    chainSw 0*1.00000001 < 12.7 ∧ chainSw 1*1.00000001 < 1.27 ∧ chainSw 2*1.00000001 < 0.034 ∧
      chainSw 6*1.00000001 < 3.2e-6 ∧ chainSw 7*1.00000001 < 9e-6 ∧
      chainSw 8*1.00000001 < 1.1e-12 := by
  simp only [chainSw, weight_eq_0, weight_eq_1, weight_eq_2, weight_eq_6, weight_eq_7,
    weight_eq_8, up]
  norm_num

#print axioms chain_weights

end Karman.Wake
