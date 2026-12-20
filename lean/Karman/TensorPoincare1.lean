import Mathlib
import Karman.ProjPoincare

/-! # Tensor Poincaré, part 1: orthonormal real polynomials on an interval

`pip x₀ a p q = ∫_{x₀}^{x₀+a} p q` and `IsONB x₀ a n φ`: `φ 0, …, φ (n-1)` are orthonormal for `pip`, of
degree `< n`, and span the polynomials of degree `< n` (each `X ^ k`, `k < n`, is its own Fourier sum).
`exists_onb`: such a family exists for every `n` when `0 < a` (Gram–Schmidt by hand).
Spec: `../notes/lean/tensor-poincare-spec.md`.
-/

noncomputable section
namespace Karman.Wake.Poinc
open Polynomial MeasureTheory Set

/-- The L²(x₀, x₀ + a) inner product of real polynomials. -/
def pip (x₀ a : ℝ) (p q : ℝ[X]) : ℝ := ∫ x in x₀..x₀ + a, p.eval x * q.eval x

lemma pip_comm (x₀ a : ℝ) (p q : ℝ[X]) : pip x₀ a p q = pip x₀ a q p := by
  unfold pip; congr 1; ext x; ring

lemma pip_intble (x₀ a : ℝ) (p q : ℝ[X]) :
    IntervalIntegrable (fun x => p.eval x * q.eval x) volume x₀ (x₀ + a) :=
  (p.continuous.mul q.continuous).intervalIntegrable _ _

lemma pip_sub_right (x₀ a : ℝ) (p q r : ℝ[X]) :
    pip x₀ a p (q - r) = pip x₀ a p q - pip x₀ a p r := by
  unfold pip
  rw [← intervalIntegral.integral_sub (pip_intble _ _ _ _) (pip_intble _ _ _ _)]
  congr 1; ext x; simp only [eval_sub]; ring

lemma pip_add_right (x₀ a : ℝ) (p q r : ℝ[X]) :
    pip x₀ a p (q + r) = pip x₀ a p q + pip x₀ a p r := by
  unfold pip
  rw [← intervalIntegral.integral_add (pip_intble _ _ _ _) (pip_intble _ _ _ _)]
  congr 1; ext x; simp only [eval_add]; ring

lemma pip_C_mul_right (x₀ a : ℝ) (p q : ℝ[X]) (c : ℝ) :
    pip x₀ a p (C c * q) = c * pip x₀ a p q := by
  unfold pip
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext x; simp only [eval_mul, eval_C]; ring

lemma pip_C_mul_left (x₀ a : ℝ) (p q : ℝ[X]) (c : ℝ) :
    pip x₀ a (C c * p) q = c * pip x₀ a p q := by
  rw [pip_comm, pip_C_mul_right, pip_comm]

lemma pip_sum_right (x₀ a : ℝ) (p : ℝ[X]) (s : Finset ℕ) (c : ℕ → ℝ) (q : ℕ → ℝ[X]) :
    pip x₀ a p (∑ i ∈ s, C (c i) * q i) = ∑ i ∈ s, c i * pip x₀ a p (q i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold pip; simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, pip_add_right, pip_C_mul_right, ih]

/-- A nonzero real polynomial has positive square integral over an interval of positive length. -/
lemma pip_self_pos {x₀ a : ℝ} (ha : 0 < a) {p : ℝ[X]} (hp : p ≠ 0) : 0 < pip x₀ a p p := by
  unfold pip
  have hnn : 0 ≤ᵐ[volume] fun x => p.eval x * p.eval x :=
    Filter.Eventually.of_forall fun x => mul_self_nonneg _
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae hnn (pip_intble _ _ _ _)]
  refine ⟨by linarith, ?_⟩
  have hfin : {x : ℝ | IsRoot p x}.Finite := by
    by_contra h
    exact hp (eq_zero_of_infinite_isRoot p h)
  have hsub : Ioc x₀ (x₀ + a) ⊆ (Function.support (fun x => p.eval x * p.eval x) ∩ Ioc x₀ (x₀ + a))
      ∪ {x : ℝ | IsRoot p x} := by
    intro x hx
    by_cases hr : IsRoot p x
    · exact Or.inr hr
    · refine Or.inl ⟨?_, hx⟩
      simp only [Function.mem_support]
      exact mul_ne_zero hr hr
  have h1 : volume (Ioc x₀ (x₀ + a)) ≤ volume (Function.support (fun x => p.eval x * p.eval x)
      ∩ Ioc x₀ (x₀ + a)) := by
    calc volume (Ioc x₀ (x₀ + a))
        ≤ volume ((Function.support (fun x => p.eval x * p.eval x) ∩ Ioc x₀ (x₀ + a))
            ∪ {x : ℝ | IsRoot p x}) := measure_mono hsub
      _ ≤ volume (Function.support (fun x => p.eval x * p.eval x) ∩ Ioc x₀ (x₀ + a))
            + volume {x : ℝ | IsRoot p x} := measure_union_le _ _
      _ = _ := by rw [hfin.measure_zero, add_zero]
  refine lt_of_lt_of_le ?_ h1
  rw [Real.volume_Ioc]
  simp only [add_sub_cancel_left, ENNReal.ofReal_pos]
  exact ha

/-- `φ 0, …, φ (n-1)` is an orthonormal basis, for `pip x₀ a`, of the real polynomials of degree `< n`. -/
structure IsONB (x₀ a : ℝ) (n : ℕ) (φ : ℕ → ℝ[X]) : Prop where
  orth : ∀ i < n, ∀ j < n, pip x₀ a (φ i) (φ j) = if i = j then 1 else 0
  deg : ∀ i < n, (φ i).natDegree < n
  span : ∀ k < n, (X ^ k : ℝ[X]) = ∑ i ∈ Finset.range n, C (pip x₀ a (φ i) (X ^ k)) * φ i

/-- Fourier coefficients against an orthonormal family kill the Kronecker sum. -/
lemma sum_kron (s : Finset ℕ) (c : ℕ → ℝ) {j : ℕ} (hj : j ∈ s) :
    ∑ i ∈ s, c i * (if j = i then (1 : ℝ) else 0) = c j := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq s j c]; simp [hj]

lemma IsONB.step {x₀ a : ℝ} (ha : 0 < a) {n : ℕ} {φ : ℕ → ℝ[X]} (h : IsONB x₀ a n φ) :
    ∃ φ' : ℕ → ℝ[X], IsONB x₀ a (n + 1) φ' := by
  classical
  set S : ℝ[X] := ∑ i ∈ Finset.range n, C (pip x₀ a (φ i) (X ^ n)) * φ i with hS
  set ψ : ℝ[X] := X ^ n - S with hψ
  -- ψ is orthogonal to the old family
  have hψorth : ∀ j < n, pip x₀ a (φ j) ψ = 0 := by
    intro j hj
    rw [hψ, pip_sub_right, hS, pip_sum_right]
    have : ∑ i ∈ Finset.range n, pip x₀ a (φ i) (X ^ n) * pip x₀ a (φ j) (φ i)
        = pip x₀ a (φ j) (X ^ n) := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [h.orth j hj i (Finset.mem_range.1 hi)])]
      exact sum_kron _ _ (Finset.mem_range.2 hj)
    rw [this, sub_self]
  -- ψ has leading coefficient 1 at n, hence is nonzero
  have hcoeff : ψ.coeff n = 1 := by
    rw [hψ, coeff_sub, coeff_X_pow_self, hS, finsetSum_coeff]
    have : ∀ i ∈ Finset.range n, (C (pip x₀ a (φ i) (X ^ n)) * φ i).coeff n = 0 := by
      intro i hi
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (h.deg i (Finset.mem_range.1 hi)), mul_zero]
    rw [Finset.sum_eq_zero this, sub_zero]
  have hψne : ψ ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  have hψdeg : ψ.natDegree ≤ n := by
    rw [hψ]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le n) ?_)
    rw [hS]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (natDegree_C_mul_le _ _).trans (h.deg i (Finset.mem_range.1 hi)).le
  set N : ℝ := pip x₀ a ψ ψ with hN
  have hNpos : 0 < N := pip_self_pos ha hψne
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  obtain ⟨e, he⟩ : ∃ e : ℝ[X], e = C (Real.sqrt N)⁻¹ * ψ := ⟨_, rfl⟩
  refine ⟨fun i => if i = n then e else φ i, ?_⟩
  have hold : ∀ i < n, (if i = n then e else φ i) = φ i := fun i hi => if_neg hi.ne
  have hsum_old : ∀ q : ℝ[X], ∑ i ∈ Finset.range n,
      C (pip x₀ a (if i = n then e else φ i) q) * (if i = n then e else φ i)
      = ∑ i ∈ Finset.range n, C (pip x₀ a (φ i) q) * φ i := fun q =>
    Finset.sum_congr rfl fun i hi => by rw [hold i (Finset.mem_range.1 hi)]
  have heorth : ∀ j < n, pip x₀ a e (φ j) = 0 := by
    intro j hj; rw [he, pip_C_mul_left, pip_comm, hψorth j hj, mul_zero]
  have hee : pip x₀ a e e = 1 := by
    rw [he, pip_C_mul_left, pip_C_mul_right, ← hN, ← mul_assoc, ← mul_inv, ← sq,
      Real.sq_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
  -- pip of e against an old X^k (k < n) vanishes
  have heX : ∀ k < n, pip x₀ a e (X ^ k) = 0 := by
    intro k hk
    rw [h.span k hk, pip_sum_right]
    exact Finset.sum_eq_zero fun i hi => by rw [heorth i (Finset.mem_range.1 hi), mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · simp only [hold i hi, hold j hj]; exact h.orth i hi j hj
    · subst hj; simp only [hold i hi, if_true, if_neg hi.ne]; rw [pip_comm]; exact heorth i hi
    · subst hi; simp only [hold j hj, if_true, if_neg hj.ne']; exact heorth j hj
    · subst hi; subst hj; simp only [if_true]; exact hee
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [hold i hi]; exact (h.deg i hi).trans (Nat.lt_succ_self n)
    · subst hi; simp only [if_true, he]
      exact Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans hψdeg)
  · intro k hk
    rw [Finset.sum_range_succ, hsum_old, if_pos rfl]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · rw [heX k hk, C_0, zero_mul, add_zero]; exact h.span k hk
    · subst hk
      have hX : (X ^ k : ℝ[X]) = ψ + S := by rw [hψ, sub_add_cancel]
      have hpe : pip x₀ a e (X ^ k) = (Real.sqrt N)⁻¹ * N := by
        rw [hX, pip_add_right, hS, pip_sum_right]
        rw [Finset.sum_eq_zero fun i hi => by rw [heorth i (Finset.mem_range.1 hi), mul_zero]]
        rw [add_zero, he, pip_C_mul_left, ← hN]
      have hc : (Real.sqrt N)⁻¹ * N * (Real.sqrt N)⁻¹ = 1 := by
        rw [mul_right_comm, ← mul_inv, ← sq, Real.sq_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
      rw [hpe, he, ← mul_assoc, ← C_mul, hc, C_1, one_mul, ← hS]
      exact hX.trans (add_comm _ _)

theorem exists_onb {x₀ a : ℝ} (ha : 0 < a) (n : ℕ) : ∃ φ : ℕ → ℝ[X], IsONB x₀ a n φ := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ n ih => obtain ⟨φ, hφ⟩ := ih; exact hφ.step ha

end Karman.Wake.Poinc
