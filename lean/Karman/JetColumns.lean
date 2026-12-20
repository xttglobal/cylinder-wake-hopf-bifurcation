import Karman.JetProjection
import Karman.WideScalar
import Karman.WideJoin

/-! # The jet columns as the verified program certifies them

`JetCertified` is the comparison made by `compare` in
`../karman/rigour/certificates/oscillation/proof/jet.py:47–72` (karman fb00dd7, ledger rows J0–J1,
record `proof/test-jet.txt`), on the stored numbers `rr dr vv dv pairing` of `JetData`
(`data/jet.hex`, from `jetC_data.npz`, SHA-256 b483ffd5…, the archive the program reads):

* every true stress column has norm at most `rr + dr` (`assert b<=g+h`, n < 13);
* every true trial column has norm at most `vv + dv`, and the constant one at least `vv - dv`
  (`assert b<=g+h`, `assert a>=g-h` at n = 13);
* every true pairing differs from the stored complex number by less than
  `rr·dv + dr·(vv+dv) + 1e-8·rr·vv` (`allowed`, `assert frac<1`).

It replaces the earlier route through polynomial surrogates `r₀ v₀`, a floating Gram model and a
floating dot-product model (`cylinder_gram`, `cylinder_grid`), none of which a verified program proves.
`jet_columns` gives every bound the spectral argument used from that route. -/

namespace Karman.Wake
open JetData

def JetCertified {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V : ℕ → ℕ → E) (em : E →ₗᵢ[ℂ] F) (rT : ℕ → ℕ → F) : Prop :=
  (∀ k ≤ 1, ∀ i ∈ Finset.range 13, ‖rT k i‖ ≤ rr k i + dr k i) ∧
  (∀ k ≤ 1, ∀ j ∈ Finset.range 6, ‖em (V k j)‖ ≤ vv k j + dv k j) ∧
  (∀ k ≤ 1, vv k 0 - dv k 0 ≤ ‖em (V k 0)‖) ∧
  (∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
    ‖(if k = 0 then inner ℂ (em (V (1-k) j)) (rT k i) else inner ℂ (rT k i) (em (V (1-k) j))) -
      pairing k i j‖ ≤
      rr k i * dv (1-k) j + dr k i * (vv (1-k) j + dv (1-k) j) + 0.00000001 * rr k i * vv (1-k) j)

private theorem le_inflate {x : ℝ} (h : 0 ≤ x) (c : ℝ) (hc : 1 ≤ c) : x ≤ x * c :=
  le_mul_of_one_le_right h hc

/-- The bounds of `jet_projection`, `wide_stress` and the wide pairing of `wide_grid`,
from the certified comparisons and the Riesz identity of the stress columns. -/
theorem jet_columns {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (R V : ℕ → ℕ → E) (em : E →ₗᵢ[ℂ] F) (rT : ℕ → ℕ → F)
    (hRiesz : ∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ u, inner ℂ u (R k i) = inner ℂ (em u) (rT k i))
    (hJet : JetCertified V em rT) :
    (∀ k ≤ 1, ∀ i ∈ Finset.range 13, ‖R k i‖ ≤ checkR k i) ∧
    (∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖inner ℂ (V 1 j) (R 0 i) - pairing 0 i j‖ ≤ wideFee i j * 1.00000001) ∧
    (∀ a ≤ 1, ∀ i ∈ Finset.range 13, ‖R a i‖ ≤ up * (rr a i + dr a i)) ∧
    (∀ a ≤ 1, ∀ i ∈ Finset.range 6, ‖V a i‖ ≤ checkV a i) ∧
    (∀ a ≤ 1, checkBase a ≤ ‖V a 0‖) ∧
    (∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖(if k = 0 then inner ℂ (V (1-k) j) (R k i) else inner ℂ (R k i) (V (1-k) j)) -
        pairing k i j‖ ≤ allowance k i j) := by
  obtain ⟨hr, hv, hb, hp⟩ := hJet
  have hR (k : ℕ) (hk : k ≤ 1) (i : ℕ) (hi : i ∈ Finset.range 13) : ‖R k i‖ ≤ rr k i + dr k i :=
    (jet_pair_proj em _ 0 _ (hRiesz k hk i hi)).1.trans (hr k hk i hi)
  -- The pairing of the true columns, in the order of the Lean statement.
  have hpair (k : ℕ) (hk : k ≤ 1) (i : ℕ) (hi : i ∈ Finset.range 13) (j : ℕ)
      (hj : j ∈ Finset.range 6) :
      ‖(if k = 0 then inner ℂ (V (1-k) j) (R k i) else inner ℂ (R k i) (V (1-k) j)) -
        pairing k i j‖ ≤
      rr k i * dv (1-k) j + dr k i * (vv (1-k) j + dv (1-k) j) + 0.00000001 * rr k i * vv (1-k) j := by
    obtain ⟨_, h₁, h₂⟩ := jet_pair_proj em _ (V (1-k) j) _ (hRiesz k hk i hi)
    rw [h₁, h₂]
    exact hp k hk i hi j hj
  refine ⟨fun k hk i hi => ?_, fun i hi j hj => ?_, fun k hk i hi => ?_, fun k hk i hi => ?_,
    fun k hk => ?_, fun k hk i hi j hj => ?_⟩
  · have h := hR k hk i hi
    exact h.trans (le_inflate ((norm_nonneg _).trans h) _ (by norm_num))
  · have h := hpair 0 (by decide) i hi j hj
    simp only [if_pos rfl] at h
    have h0 := (norm_nonneg _).trans h
    unfold wideFee
    refine h.trans ?_
    have h1 := le_inflate h0 1.00000001 (by norm_num)
    have h2 : (0:ℝ) ≤ 1 / 10 ^ 140 := by positivity
    nlinarith
  · have h := hR k hk i hi
    rw [mul_comm]
    exact h.trans (le_inflate ((norm_nonneg _).trans h) _ (by norm_num [up]))
  · have h := hv k hk i hi
    rw [em.norm_map] at h
    exact h.trans (le_inflate ((norm_nonneg _).trans h) _ (by norm_num))
  · have h := hb k hk
    rw [em.norm_map] at h
    unfold checkBase
    rcases le_total 0 (vv k 0 - dv k 0) with h0 | h0
    · rw [div_le_iff₀ (by norm_num)]
      nlinarith [norm_nonneg (V k 0)]
    · exact (div_nonpos_of_nonpos_of_nonneg h0 (by norm_num)).trans (norm_nonneg _)
  · have h := hpair k hk i hi j hj
    have h0 := (norm_nonneg _).trans h
    unfold allowance
    have h1 := le_inflate h0 up (by norm_num [up])
    have h2 : (0:ℝ) ≤ 1 / 10 ^ 135 := by positivity
    linarith

#print axioms jet_columns

end Karman.Wake
