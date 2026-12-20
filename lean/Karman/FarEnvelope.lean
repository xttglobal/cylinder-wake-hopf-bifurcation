import Karman.CentreCells

/-! # The thirteen far premises from one envelope of the base field

`LowCellsData.FarCertified k` (2 ≤ k ≤ 12) and `CentreCells.FarCertifiedOne` ask that the cell symbol
`symK cc η lm k x` be negative semidefinite (as a real quadratic form, `LogPolar.rqf`) for every `x` with
`radius x ≥ 17000`. Here all thirteen are derived from one statement `FarEnvelope` about the base field
U = `centreField LC` = e₁ + C(λ_c) on `radius x ≥ 17000`: the strain of U has quadratic form bounded below by
`−0.0007·|z|²`, `|curl U| ≤ 0.002` and `|U|² ≤ 1.1`.

Proof: `rqf (symK cc η lm k x) z = (A + sc)·|z|² − LC·⟨z, E z⟩` with A = `aK cc lm k`, sc the scalar part of `mat`
(`DriftStrain.sc`), so for δ = `rotDelta k` ≥ 0 and η > 0,
`rqf ≤ (A + LC·0.0007 + δ·LC/2·0.002 + (δ·LC)²·1.1/(4η))·|z|²` (`rqf_symK_le`), and the bracket is
negative for each k = 1, …, 12 with the constants of `cells.py:parameters(k)` (exact rational arithmetic; `farN_one_neg`, `farN_neg`).
-/

noncomputable section
namespace Karman.Wake
open VK VK.DriftStrain LowCells LowCellsData

/-- **The far-field envelope of the base field** U = e₁ + C(λ_c) (`centreField LC`) on `radius x ≥ 17000`:
(i) the strain quadratic form of U is ≥ −0.0007·|z|² (operator-norm bound of the strain),
(ii) |curl U| ≤ 0.002, (iii) |U|² ≤ 1.1.

Constants: the program's far-field bounds at r = 17000 (`rotate.py:exterior()` at karman commit 26d4411) are
(d0, d1, d2) = (2.447246381e-4, 4.878983722e-4, 0.0302373056) (operator-norm bound of the strain of U = e₁ + C, bound
of |curl U|, bound of |U|² − 1). The constants here, (7·10⁻⁴, 2·10⁻³, 0.1), are larger, chosen inside the slack of the
binding case k = 1 (N₁ = −.0072 instead of −.0213; `notes/lean/envelope-plan.md`), so that elementary majorants of the
Oseen column (y e^{−y²} ≤ 1/2 in place of 1/√(2e)) suffice to prove them. A premise until the envelope lane closes. -/
def FarEnvelope : Prop := ∀ x : Point, 17000 ≤ radius x →
    (∀ z : Idx → ℝ, -(∑ k : Idx, ∑ i : Idx, strain (centreField LC) x k i * z k * z i) ≤
        0.0007 * ∑ k : Idx, z k ^ 2) ∧
    |curlB (centreField LC) x| ≤ 0.002 ∧
    centreField LC x 0 ^ 2 + centreField LC x 1 ^ 2 ≤ 1.1

/-- The far bracket N = A + LC·d0 + δ·LC/2·d1 + (δ·LC)²·(1 + d2)/(4η), with the rounded envelope constants. -/
def farN (cc η lm : ℝ) (k : ℕ) : ℝ :=
  aK cc lm k + LC * 0.0007 + rotDelta k * LC / 2 * 0.002 + (rotDelta k * LC) ^ 2 * 1.1 / (4 * η)

/-- The quadratic form of the symbol, expanded. -/
lemma rqf_symK_eq (cc η lm : ℝ) (k : ℕ) (x : Point) (z : Idx → ℝ) :
    LogPolar.rqf (symK cc η lm k x) z =
      (aK cc lm k + sc (centreField LC) LC (rotDelta k) η x) * ∑ i : Idx, z i ^ 2 -
        LC * ∑ k' : Idx, ∑ i : Idx, strain (centreField LC) x k' i * z k' * z i := by
  simp only [LogPolar.rqf, symK_apply, mat, Fin.sum_univ_two, Fin.isValue]
  simp only [Fin.isValue, if_true, one_ne_zero, zero_ne_one, if_false]
  ring

/-- **The generic far bound**: from the envelope, for η > 0 and δ_k ≥ 0, `rqf (symK …) z ≤ farN · |z|²`. -/
lemma rqf_symK_le (h : FarEnvelope) {x : Point} (hx : 17000 ≤ radius x) (cc η lm : ℝ) (k : ℕ)
    (hη : 0 < η) (hδ : 0 ≤ rotDelta k) (z : Idx → ℝ) :
    LogPolar.rqf (symK cc η lm k x) z ≤ farN cc η lm k * ∑ i : Idx, z i ^ 2 := by
  obtain ⟨hS, hC, hU⟩ := h x hx
  have hS' := hS z
  rw [rqf_symK_eq]
  have hL : 0 < LC := by norm_num [LC]
  have hz : 0 ≤ ∑ i : Idx, z i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (z i))
  have hsc : sc (centreField LC) LC (rotDelta k) η x ≤
      rotDelta k * LC / 2 * 0.002 + (rotDelta k * LC) ^ 2 * 1.1 / (4 * η) := by
    unfold sc
    have h1 : rotDelta k ^ 2 * LC ^ 2 / (4 * η) * (centreField LC x 0 ^ 2 + centreField LC x 1 ^ 2) ≤
        (rotDelta k * LC) ^ 2 * 1.1 / (4 * η) := by
      have hc : 0 ≤ rotDelta k ^ 2 * LC ^ 2 / (4 * η) := by positivity
      calc _ ≤ rotDelta k ^ 2 * LC ^ 2 / (4 * η) * 1.1 := mul_le_mul_of_nonneg_left hU hc
        _ = _ := by ring
    have h2 : rotDelta k * LC / 2 * |curlB (centreField LC) x| ≤ rotDelta k * LC / 2 * 0.002 :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    linarith
  have h3 : (aK cc lm k + sc (centreField LC) LC (rotDelta k) η x) * ∑ i : Idx, z i ^ 2 ≤
      (aK cc lm k + rotDelta k * LC / 2 * 0.002 + (rotDelta k * LC) ^ 2 * 1.1 / (4 * η)) *
        ∑ i : Idx, z i ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hz
  have h4 : -(LC * ∑ k' : Idx, ∑ i : Idx, strain (centreField LC) x k' i * z k' * z i) ≤
      LC * (0.0007 * ∑ i : Idx, z i ^ 2) := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hS' hL.le
  unfold farN
  nlinarith [h3, h4]

/-- N₁ < 0 with the k = 1 constants (c = fl(.3), η = fl(.35), l_m = fl(.0075)). -/
lemma farN_one_neg : farN cLo etaLo CentreCells.lmOne 1 < 0 := by
  rw [farN, aK, Freq.kapK_eq le_rfl (by norm_num)]
  norm_num [rotKappa, rotDelta, omP, freqP, LC, cLo, etaLo, CentreCells.lmOne]

/-- N_k < 0 with the constants of `cells.py:parameters(k)`, 2 ≤ k ≤ 12. -/
lemma farN_neg {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 12) : farN (ccP k) (etaP k) (lmP k) k < 0 := by
  rw [farN, aK, Freq.kapK_eq (by omega) hk]
  interval_cases k <;>
    norm_num [ccP, etaP, lmP, rotKappa, rotDelta, omP, freqP, LC, cLo, etaLo, lmLo, cHi, lmHi]

lemma far_conclude {q N S : ℝ} (hq : q ≤ N * S) (hN : N < 0) (hS : 0 ≤ S) : q ≤ 0 :=
  hq.trans (mul_nonpos_of_nonpos_of_nonneg hN.le hS)

/-- **The far premise of harmonic k (2 ≤ k ≤ 12) from the envelope.** -/
theorem farCertified_of_env (h : FarEnvelope) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 12) :
    LowCellsData.FarCertified k := by
  intro x hx z
  have hη : 0 < etaP k := by unfold etaP; split_ifs <;> norm_num [cHi, etaLo]
  have hδ : 0 ≤ rotDelta k := by interval_cases k <;> norm_num [rotDelta]
  exact far_conclude (rqf_symK_le h hx _ _ _ k hη hδ z) (farN_neg hk2 hk)
    (Finset.sum_nonneg (fun i _ => sq_nonneg (z i)))

/-- **The far premise of harmonic 1 from the envelope.** -/
theorem farCertifiedOne_of_env (h : FarEnvelope) : CentreCells.FarCertifiedOne := by
  intro x hx z
  exact far_conclude (rqf_symK_le h hx _ _ _ 1 (by norm_num [etaLo]) (by norm_num [rotDelta]) z) farN_one_neg
    (Finset.sum_nonneg (fun i _ => sq_nonneg (z i)))

end Karman.Wake

#print axioms Karman.Wake.rqf_symK_le
#print axioms Karman.Wake.farCertified_of_env
#print axioms Karman.Wake.farCertifiedOne_of_env
