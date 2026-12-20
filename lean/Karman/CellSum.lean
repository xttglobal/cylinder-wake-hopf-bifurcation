import Karman.LogPolarCell
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-! # Assembly of the per-cell certified inequalities over the upper half of the exterior domain

Spec: `../notes/lean/cell-sum-spec.md`, "Module 1". Log: `../notes/lean/cell-sum/log.md`.
-/

noncomputable section
namespace Karman.Wake.LogPolar
open MeasureTheory Set Real Polynomial
open scoped ComplexConjugate NNReal ENNReal

/-! ## Normalised shifted Legendre polynomials -/

/-- `√(2j+1) · P̃_j` as a real polynomial, `P̃_j = Polynomial.shiftedLegendre j`. -/
def legP (j : ℕ) : ℝ[X] :=
  C (Real.sqrt (2 * j + 1)) * (shiftedLegendre j).map (Int.castRingHom ℝ)

/-- `ℓ_j(t) = √(2j+1) · P̃_j(t)`, orthonormal on `[0, 1]`. -/
def legN (j : ℕ) (t : ℝ) : ℝ := (legP j).eval t

/-- The coefficient `(-1)^k C(j,k) C(j+k,j)` of `P̃_j`. -/
def legC (j k : ℕ) : ℤ := (-1) ^ k * (j.choose k : ℤ) * ((j + k).choose j : ℤ)

/-- `lcm(1, …, 15)`: a common denominator of the moments `∫₀¹ t^s`, `s ≤ 14`. -/
def legD : ℤ := 360360

/-- `legD · ∫₀¹ P̃_j P̃_j'` as an exact integer sum (`k + l + 1 ≤ 15` divides `legD`). -/
def legZ (j j' : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j' + 1),
    legC j k * legC j' l * (legD / ((k + l + 1 : ℕ) : ℤ))

/-- The exact table: `legD ∫₀¹ P̃_j P̃_j' = δ_{jj'} legD/(2j+1)` for `j, j' ≤ 7`. -/
lemma legZ_table : ∀ j < 8, ∀ j' < 8,
    legZ j j' = if j = j' then legD / ((2 * j + 1 : ℕ) : ℤ) else 0 := by
  decide +kernel

/-- `legD` is divisible by every `s ≤ 15`, `s ≥ 1`. -/
lemma legD_div : ∀ s : ℕ, s < 16 → 0 < s → legD / (s : ℤ) * (s : ℤ) = legD := by
  decide +kernel

lemma eval_map_sL (j : ℕ) (t : ℝ) :
    ((shiftedLegendre j).map (Int.castRingHom ℝ)).eval t =
      ∑ k ∈ Finset.range (j + 1), (legC j k : ℝ) * t ^ k := by
  have hd : ((shiftedLegendre j).map (Int.castRingHom ℝ)).natDegree < j + 1 :=
    Nat.lt_succ_of_le ((natDegree_map_le).trans (natDegree_shiftedLegendre j).le)
  rw [eval_eq_sum_range' hd]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_map, coeff_shiftedLegendre, legC]
  simp

lemma integral_poly_mul (s₁ s₂ : Finset ℕ) (a b : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..1, (∑ k ∈ s₁, a k * t ^ k) * (∑ l ∈ s₂, b l * t ^ l) =
      ∑ k ∈ s₁, ∑ l ∈ s₂, a k * b l / (k + l + 1) := by
  have e : ∀ t : ℝ, (∑ k ∈ s₁, a k * t ^ k) * (∑ l ∈ s₂, b l * t ^ l) =
      ∑ k ∈ s₁, ∑ l ∈ s₂, a k * b l * t ^ (k + l) := fun t => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [pow_add]; ring
  simp_rw [e]
  have hc : ∀ k l, Continuous fun t : ℝ => a k * b l * t ^ (k + l) := fun k l =>
    continuous_const.mul (continuous_pow _)
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (continuous_finsetSum _ fun l _ => hc k l).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum fun l _ => (hc k l).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  push_cast
  ring

/-- **Orthonormality of `ℓ_j` on `[0, 1]`**, `j, j' ≤ 7` (exact evaluation). -/
theorem legN_orth {j j' : ℕ} (hj : j ≤ 7) (hj' : j' ≤ 7) :
    ∫ t in (0 : ℝ)..1, legN j t * legN j' t = if j = j' then 1 else 0 := by
  have e1 : ∀ t, legN j t * legN j' t = Real.sqrt (2 * j + 1) * Real.sqrt (2 * j' + 1) *
      ((∑ k ∈ Finset.range (j + 1), (legC j k : ℝ) * t ^ k) *
        (∑ l ∈ Finset.range (j' + 1), (legC j' l : ℝ) * t ^ l)) := fun t => by
    simp only [legN, legP, eval_mul, eval_C, eval_map_sL]; ring
  simp_rw [e1]
  rw [intervalIntegral.integral_const_mul, integral_poly_mul]
  have hD : (legD : ℝ) ≠ 0 := by norm_num [legD]
  have hterm : ∀ k ∈ Finset.range (j + 1), ∀ l ∈ Finset.range (j' + 1),
      (legC j k : ℝ) * legC j' l / (k + l + 1) =
        ((legC j k * legC j' l * (legD / ((k + l + 1 : ℕ) : ℤ)) : ℤ) : ℝ) / legD := by
    intro k hk l hl
    rw [Finset.mem_range] at hk hl
    have hs := legD_div (k + l + 1) (by omega) (by omega)
    have hsR : ((legD / ((k + l + 1 : ℕ) : ℤ) : ℤ) : ℝ) * ((k : ℝ) + l + 1) = (legD : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hs
      push_cast at this ⊢
      exact this
    have hpos : ((k : ℝ) + l + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff hpos hD, ← hsR]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => hterm k hk l hl]
  have hZ : (∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j' + 1),
      ((legC j k * legC j' l * (legD / ((k + l + 1 : ℕ) : ℤ)) : ℤ) : ℝ) / legD) =
      (legZ j j' : ℝ) / legD := by
    simp only [legZ, Int.cast_sum, Finset.sum_div]
  rw [hZ, legZ_table j (by omega) j' (by omega)]
  split_ifs with h
  · subst h
    have hs := legD_div (2 * j + 1) (by omega) (by omega)
    have hsR : ((legD / ((2 * j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (2 * (j : ℝ) + 1) = (legD : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hs
      push_cast at this ⊢
      exact this
    have h2 : (0 : ℝ) ≤ 2 * j + 1 := by positivity
    rw [Real.mul_self_sqrt h2, ← hsR]
    have h3 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have h4 : ((legD / ((2 * j + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsR; exact hD hsR.symm
    field_simp
  · simp

/-- Change of variables `x = x₀ + a t`. -/
lemma integral_affine (g : ℝ → ℝ) {x₀ a : ℝ} (ha : a ≠ 0) :
    ∫ x in x₀..x₀ + a, g ((x - x₀) / a) = a * ∫ t in (0 : ℝ)..1, g t := by
  have e : ∀ x, (x - x₀) / a = x / a - x₀ / a := fun x => sub_div _ _ _
  simp_rw [e]
  rw [intervalIntegral.integral_comp_div_sub (fun t => g t) ha, smul_eq_mul]
  congr 2
  · ring
  · field_simp; ring

lemma legN_orth_scaled {j j' : ℕ} (hj : j ≤ 7) (hj' : j' ≤ 7) {x₀ a : ℝ} (ha : a ≠ 0) :
    ∫ x in x₀..x₀ + a, legN j ((x - x₀) / a) * legN j' ((x - x₀) / a) =
      a * if j = j' then 1 else 0 := by
  rw [integral_affine (fun t => legN j t * legN j' t) ha, legN_orth hj hj']

/-! ## The orthonormal family on an interval and its spanning property -/

/-- `pip` against a finite combination (any index type). -/
lemma pip_finsum {ι : Type*} (s : Finset ι) (x₀ a : ℝ) (p : ℝ[X]) (c : ι → ℝ) (q : ι → ℝ[X]) :
    Poinc.pip x₀ a p (∑ i ∈ s, C (c i) * q i) = ∑ i ∈ s, c i * Poinc.pip x₀ a p (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; unfold Poinc.pip; simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Poinc.pip_add_right, Poinc.pip_C_mul_right, ih]

/-- An orthonormal family of `n` polynomials of degree `< n` is an `IsONB` (it spans, by dimension). -/
theorem onb_of_orth {x₀ a : ℝ} {n : ℕ} {φ : ℕ → ℝ[X]}
    (horth : ∀ i < n, ∀ j < n, Poinc.pip x₀ a (φ i) (φ j) = if i = j then 1 else 0)
    (hdeg : ∀ i < n, (φ i).natDegree < n) : Poinc.IsONB x₀ a n φ := by
  refine ⟨horth, hdeg, fun k hk => ?_⟩
  have hmem : ∀ i : Fin n, φ i ∈ degreeLT ℝ n := fun i =>
    mem_degreeLT.2 ((degree_le_natDegree).trans_lt (by exact_mod_cast hdeg i i.2))
  set v : Fin n → degreeLT ℝ n := fun i => ⟨φ i, hmem i⟩ with hv
  have hkron : ∀ (g : Fin n → ℝ) (i : Fin n),
      Poinc.pip x₀ a (φ i) (∑ j : Fin n, C (g j) * φ j) = g i := by
    intro g i
    rw [pip_finsum]
    have : ∀ j : Fin n, g j * Poinc.pip x₀ a (φ i) (φ j) = if i = j then g j else 0 := by
      intro j
      rw [horth i i.2 j j.2]
      by_cases h : i = j
      · rw [if_pos (congrArg Fin.val h), if_pos h, mul_one]
      · rw [if_neg (fun h' => h (Fin.ext h')), if_neg h, mul_zero]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_ite_eq]
    simp
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : ∑ j : Fin n, C (g j) * φ j = 0 := by
      have := congrArg Subtype.val hg
      simpa [hv, Submodule.coe_sum, Polynomial.smul_eq_C_mul] using this
    have h2 := hkron g i
    rw [h1] at h2
    rw [← h2]
    unfold Poinc.pip; simp
  haveI : FiniteDimensional ℝ (degreeLT ℝ n) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℝ n).symm
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (degreeLT ℝ n) := by
    rw [Fintype.card_fin, (degreeLTEquiv ℝ n).finrank_eq, Module.finrank_fin_fun]
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  have hXm : (Polynomial.X ^ k : ℝ[X]) ∈ degreeLT ℝ n := mem_degreeLT.2 (by
    rw [degree_X_pow]; exact_mod_cast hk)
  have hX : (⟨Polynomial.X ^ k, hXm⟩ : degreeLT ℝ n) ∈ Submodule.span ℝ (range v) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hX
  have hc' : ∑ j : Fin n, C (c j) * φ j = Polynomial.X ^ k := by
    have := congrArg Subtype.val hc
    simpa [hv, Submodule.coe_sum, Polynomial.smul_eq_C_mul] using this
  have hcoef : ∀ i : Fin n, Poinc.pip x₀ a (φ i) (Polynomial.X ^ k) = c i := fun i => by
    rw [← hc']; exact hkron c i
  rw [← Fin.sum_univ_eq_sum_range (fun i => C (Poinc.pip x₀ a (φ i) (Polynomial.X ^ k)) * φ i) n]
  conv_lhs => rw [← hc']
  exact Finset.sum_congr rfl fun i _ => by rw [hcoef i]

/-- `ℓ_j` moved to `[x₀, x₀ + a]`: `x ↦ ℓ_j((x - x₀)/a)`. -/
def legA (x₀ a : ℝ) (j : ℕ) : ℝ[X] := (legP j).comp (C a⁻¹ * (Polynomial.X - C x₀))

/-- `ℓ_j` moved to `[x₀, x₀ + a]` and normalised: `(1/√a) ℓ_j((x - x₀)/a)`. -/
def legI (x₀ a : ℝ) (j : ℕ) : ℝ[X] := C (Real.sqrt a)⁻¹ * legA x₀ a j

lemma eval_legA (x₀ a : ℝ) (j : ℕ) (x : ℝ) : (legA x₀ a j).eval x = legN j ((x - x₀) / a) := by
  simp only [legA, eval_mul, eval_C, eval_comp, eval_sub, eval_X, legN, div_eq_inv_mul]

lemma eval_legI (x₀ a : ℝ) (j : ℕ) (x : ℝ) :
    (legI x₀ a j).eval x = (Real.sqrt a)⁻¹ * legN j ((x - x₀) / a) := by
  rw [legI, eval_mul, eval_C, eval_legA]

lemma natDegree_legP (j : ℕ) : (legP j).natDegree ≤ j :=
  (natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans (natDegree_shiftedLegendre j).le)

lemma natDegree_legA (x₀ a : ℝ) (j : ℕ) : (legA x₀ a j).natDegree ≤ j := by
  refine (natDegree_comp_le).trans ?_
  have h1 : (C a⁻¹ * (Polynomial.X - C x₀)).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  calc (legP j).natDegree * (C a⁻¹ * (Polynomial.X - C x₀)).natDegree ≤ j * 1 :=
        Nat.mul_le_mul (natDegree_legP j) h1
    _ = j := mul_one j

lemma natDegree_legI (x₀ a : ℝ) (j : ℕ) : (legI x₀ a j).natDegree ≤ j :=
  (natDegree_C_mul_le _ _).trans (natDegree_legA x₀ a j)

lemma continuous_legN (j : ℕ) : Continuous (legN j) := (legP j).continuous

/-- The moved Legendre family is an orthonormal basis of the polynomials of degree `≤ m ≤ 7`. -/
theorem isONB_legI {x₀ a : ℝ} (ha : 0 < a) {m : ℕ} (hm : m ≤ 7) :
    Poinc.IsONB x₀ a (m + 1) (legI x₀ a) := by
  refine onb_of_orth (fun i hi j hj => ?_) (fun i hi => (natDegree_legI x₀ a i).trans_lt hi)
  have e : ∀ x, (legI x₀ a i).eval x * (legI x₀ a j).eval x =
      (Real.sqrt a)⁻¹ ^ 2 * (legN i ((x - x₀) / a) * legN j ((x - x₀) / a)) := fun x => by
    rw [eval_legI, eval_legI]; ring
  unfold Poinc.pip
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, legN_orth_scaled (by omega) (by omega) ha.ne', inv_pow,
    Real.sq_sqrt ha.le, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

/-! ## The cell basis -/

/-- `n = 2(m₁+1)(m₂+1)`, the number of vector basis functions of a cell. -/
def cellDim (m₁ m₂ : ℕ) : ℕ := 2 * (m₁ + 1) * (m₂ + 1)

/-- The program's index order: `(k, z, l) ↦ k·(m₁+1)(m₂+1) + z·(m₂+1) + l` (`cellIdx_val`). -/
def cellIdx (m₁ m₂ : ℕ) : Fin 2 × Fin (m₁ + 1) × Fin (m₂ + 1) ≃ Fin (cellDim m₁ m₂) :=
  (Equiv.prodAssoc (Fin 2) (Fin (m₁ + 1)) (Fin (m₂ + 1))).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)

lemma cellIdx_val (m₁ m₂ : ℕ) (k : Fin 2) (z : Fin (m₁ + 1)) (l : Fin (m₂ + 1)) :
    ((cellIdx m₁ m₂) (k, z, l) : ℕ) = k * ((m₁ + 1) * (m₂ + 1)) + z * (m₂ + 1) + l := by
  simp only [cellIdx, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply]
  erw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  ring

/-- The scalar tensor function `ℓ_z((ξ - ξ₀)/a) ℓ_l((θ - θ₀)/b)`. -/
def lem2 (ξ₀ a θ₀ b : ℝ) (z l : ℕ) (q : ℝ × ℝ) : ℝ := legN z ((q.1 - ξ₀) / a) * legN l ((q.2 - θ₀) / b)

/-- The cell basis `L_ix`: component `k` is `ℓ_z((ξ - ξ₀)/a) ℓ_l((θ - θ₀)/b)`, the other `0`,
where `(k, z, l) = cellIdx⁻¹ ix`. -/
def cellL (ξ₀ a θ₀ b : ℝ) (m₁ m₂ : ℕ) (ix : Fin (cellDim m₁ m₂)) (q : ℝ × ℝ) : Idx → ℝ :=
  fun i => if i = ((cellIdx m₁ m₂).symm ix).1 then
    lem2 ξ₀ a θ₀ b ((cellIdx m₁ m₂).symm ix).2.1 ((cellIdx m₁ m₂).symm ix).2.2 q else 0

lemma continuous_lem2 (ξ₀ a θ₀ b : ℝ) (z l : ℕ) : Continuous (lem2 ξ₀ a θ₀ b z l) :=
  ((continuous_legN z).comp ((continuous_fst.sub continuous_const).div_const a)).mul
    ((continuous_legN l).comp ((continuous_snd.sub continuous_const).div_const b))

lemma continuous_cellL (ξ₀ a θ₀ b : ℝ) (m₁ m₂ : ℕ) (ix : Fin (cellDim m₁ m₂)) (i : Idx) :
    Continuous fun q => cellL ξ₀ a θ₀ b m₁ m₂ ix q i := by
  unfold cellL
  split_ifs
  · exact continuous_lem2 _ _ _ _ _ _
  · exact continuous_const

/-- A product of functions of the two coordinates integrates over a rectangle as a product. -/
lemma integral_rect_mul (f g : ℝ → ℝ) {x₀ a y₀ b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ q in Icc x₀ (x₀ + a) ×ˢ Icc y₀ (y₀ + b), f q.1 * g q.2 =
      (∫ x in x₀..x₀ + a, f x) * ∫ y in y₀..y₀ + b, g y := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul,
    Poinc.setIntegral_Icc_eq _ ha, Poinc.setIntegral_Icc_eq _ hb]

lemma lem2_orth {z l z' l' : ℕ} (hz : z ≤ 7) (hl : l ≤ 7) (hz' : z' ≤ 7) (hl' : l' ≤ 7)
    {ξ₀ a θ₀ b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b), lem2 ξ₀ a θ₀ b z l q * lem2 ξ₀ a θ₀ b z' l' q =
      (a * b) * if z = z' ∧ l = l' then 1 else 0 := by
  have h := integral_rect_mul (fun x => legN z ((x - ξ₀) / a) * legN z' ((x - ξ₀) / a))
    (fun y => legN l ((y - θ₀) / b) * legN l' ((y - θ₀) / b)) (x₀ := ξ₀) (y₀ := θ₀) ha.le hb.le
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1 with q; simp only [lem2]; ring
  rw [legN_orth_scaled hz hz' ha.ne', legN_orth_scaled hl hl' hb.ne']
  by_cases h1 : z = z' <;> by_cases h2 : l = l' <;> simp [h1, h2]

lemma sum_ite_mul_ite (k k' : Idx) (A B : ℝ) :
    ∑ i : Idx, (if i = k then A else 0) * (if i = k' then B else 0) = if k = k' then A * B else 0 := by
  by_cases h : k = k'
  · subst h; simp
  · rw [if_neg h, Fin.sum_univ_two]
    fin_cases k <;> fin_cases k' <;> simp_all

/-- **Orthonormality of the cell basis**: `∫_Q ⟨L_ix, L_jx⟩ = |Q| δ`. -/
theorem cellL_orth {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ 7) (hm₂ : m₂ ≤ 7) {ξ₀ a θ₀ b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (ix jx : Fin (cellDim m₁ m₂)) :
    ∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b),
      ∑ i : Idx, cellL ξ₀ a θ₀ b m₁ m₂ ix q i * cellL ξ₀ a θ₀ b m₁ m₂ jx q i =
        (a * b) * if ix = jx then 1 else 0 := by
  set t := (cellIdx m₁ m₂).symm ix with ht
  set t' := (cellIdx m₁ m₂).symm jx with ht'
  have e : ∀ q, ∑ i : Idx, cellL ξ₀ a θ₀ b m₁ m₂ ix q i * cellL ξ₀ a θ₀ b m₁ m₂ jx q i =
      if t.1 = t'.1 then lem2 ξ₀ a θ₀ b t.2.1 t.2.2 q * lem2 ξ₀ a θ₀ b t'.2.1 t'.2.2 q else 0 :=
    fun q => sum_ite_mul_ite _ _ _ _
  simp_rw [e]
  have hiff : ix = jx ↔ t = t' := (cellIdx m₁ m₂).symm.injective.eq_iff.symm
  by_cases h1 : t.1 = t'.1
  · simp only [if_pos h1]
    rw [lem2_orth (by omega) (by omega) (by omega) (by omega) ha hb]
    congr 1
    have : (((t.2.1 : ℕ) = t'.2.1 ∧ (t.2.2 : ℕ) = t'.2.2) ↔ ix = jx) := by
      rw [hiff, Prod.ext_iff, Prod.ext_iff, Fin.val_inj, Fin.val_inj]
      exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
    by_cases h2 : ix = jx
    · rw [if_pos (this.2 h2), if_pos h2]
    · rw [if_neg (fun h => h2 (this.1 h)), if_neg h2]
  · simp only [if_neg h1, integral_zero]
    have h2 : ix ≠ jx := fun h => h1 (by rw [hiff.1 h])
    rw [if_neg h2, mul_zero]

/-! ## Spanning: tensor polynomials are combinations of the cell basis -/

lemma isTensorPoly_lem2 {m₁ m₂ z l : ℕ} (hz : z ≤ m₁) (hl : l ≤ m₂) (ξ₀ a θ₀ b : ℝ) :
    Poinc.IsTensorPoly m₁ m₂ (fun q => ((lem2 ξ₀ a θ₀ b z l q : ℝ) : ℂ)) :=
  (Poinc.isTensorPoly_pf_mul (legA ξ₀ a z) (legA θ₀ b l)
    (Nat.lt_succ_of_le ((natDegree_legA ξ₀ a z).trans hz))
    (Nat.lt_succ_of_le ((natDegree_legA θ₀ b l).trans hl))).congr fun q => by
      simp only [Poinc.pf, eval_legA, lem2, Complex.ofReal_mul]

lemma isTensorPoly_cellL {m₁ m₂ : ℕ} (ξ₀ a θ₀ b : ℝ) (ix : Fin (cellDim m₁ m₂)) (i : Idx) :
    Poinc.IsTensorPoly m₁ m₂ (fun q => ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ)) := by
  by_cases h : i = ((cellIdx m₁ m₂).symm ix).1
  · simp only [cellL, if_pos h]
    exact isTensorPoly_lem2 (Nat.lt_succ_iff.1 ((cellIdx m₁ m₂).symm ix).2.1.2)
      (Nat.lt_succ_iff.1 ((cellIdx m₁ m₂).symm ix).2.2.2) _ _ _ _
  · simp only [cellL, if_neg h, Complex.ofReal_zero]
    exact Poinc.isTensorPoly_zero

/-- **Spanning** (scalar): a tensor polynomial of bidegree `≤ (m₁, m₂)` (`m₁, m₂ ≤ 7`) is a combination
of the `ℓ_z((ξ - ξ₀)/a) ℓ_l((θ - θ₀)/b)`, `z ≤ m₁`, `l ≤ m₂`. -/
theorem tensor_span {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ 7) (hm₂ : m₂ ≤ 7) {ξ₀ a θ₀ b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {R : ℝ × ℝ → ℂ} (hR : Poinc.IsTensorPoly m₁ m₂ R) :
    ∃ D : ℕ → ℕ → ℂ, ∀ q, R q = ∑ z ∈ Finset.range (m₁ + 1), ∑ l ∈ Finset.range (m₂ + 1),
      D z l * ((lem2 ξ₀ a θ₀ b z l q : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := hR
  have h1 := isONB_legI (x₀ := ξ₀) ha hm₁
  have h2 := isONB_legI (x₀ := θ₀) hb hm₂
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℕ → ℂ,
      α = fun z i => ((Poinc.pip ξ₀ a (legI ξ₀ a z) (Polynomial.X ^ i) : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ → ℂ,
      β = fun l j => ((Poinc.pip θ₀ b (legI θ₀ b l) (Polynomial.X ^ j) : ℝ) : ℂ) := ⟨_, rfl⟩
  refine ⟨fun z l => ∑ i ∈ Finset.range (m₁ + 1), ∑ j ∈ Finset.range (m₂ + 1),
    c i j * α z i * β l j * (((Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹ : ℝ) : ℂ), fun q => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℕ → ℕ → ℂ, F = fun i j z l =>
      c i j * (α z i * Poinc.pf (legI ξ₀ a z) q.1) * (β l j * Poinc.pf (legI θ₀ b l) q.2) :=
    ⟨_, rfl⟩
  have hx : ∀ i ∈ Finset.range (m₁ + 1), ((q.1 : ℂ)) ^ i =
      ∑ z ∈ Finset.range (m₁ + 1), α z i * Poinc.pf (legI ξ₀ a z) q.1 := fun i hi => by
    rw [hα]; exact Poinc.pow_eq_sum_pf h1 (Finset.mem_range.1 hi) q.1
  have hy : ∀ j ∈ Finset.range (m₂ + 1), ((q.2 : ℂ)) ^ j =
      ∑ l ∈ Finset.range (m₂ + 1), β l j * Poinc.pf (legI θ₀ b l) q.2 := fun j hj => by
    rw [hβ]; exact Poinc.pow_eq_sum_pf h2 (Finset.mem_range.1 hj) q.2
  set r₁ := Finset.range (m₁ + 1)
  set r₂ := Finset.range (m₂ + 1)
  calc R q = ∑ i ∈ r₁, ∑ j ∈ r₂, ∑ z ∈ r₁, ∑ l ∈ r₂, F i j z l := by
        rw [hc q]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [hx i hi, hy j hj, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hF]; ring
    _ = ∑ i ∈ r₁, ∑ z ∈ r₁, ∑ j ∈ r₂, ∑ l ∈ r₂, F i j z l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ z ∈ r₁, ∑ i ∈ r₁, ∑ j ∈ r₂, ∑ l ∈ r₂, F i j z l := Finset.sum_comm
    _ = ∑ z ∈ r₁, ∑ i ∈ r₁, ∑ l ∈ r₂, ∑ j ∈ r₂, F i j z l :=
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ z ∈ r₁, ∑ l ∈ r₂, ∑ i ∈ r₁, ∑ j ∈ r₂, F i j z l :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hF]
        simp only [Poinc.pf, eval_legI, lem2]
        push_cast
        ring

/-- **Spanning** (vector): a field whose components are tensor polynomials is `Σ c_ix L_ix`. -/
theorem cell_span {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ 7) (hm₂ : m₂ ≤ 7) {ξ₀ a θ₀ b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {P : Idx → ℝ × ℝ → ℂ} (hP : ∀ k, Poinc.IsTensorPoly m₁ m₂ (P k)) :
    ∃ c : Fin (cellDim m₁ m₂) → ℂ, ∀ q i,
      P i q = ∑ ix, c ix * ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ) := by
  choose D hD using fun k => tensor_span hm₁ hm₂ (ξ₀ := ξ₀) (θ₀ := θ₀) ha hb (hP k)
  refine ⟨fun ix => D ((cellIdx m₁ m₂).symm ix).1 ((cellIdx m₁ m₂).symm ix).2.1
    ((cellIdx m₁ m₂).symm ix).2.2, fun q i => ?_⟩
  rw [← (cellIdx m₁ m₂).sum_comp]
  simp only [cellL, Equiv.symm_apply_apply, apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero,
    mul_ite, mul_zero]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type, hD i q, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact (Fin.sum_univ_eq_sum_range (fun l => D i z l * ((lem2 ξ₀ a θ₀ b z l q : ℝ) : ℂ)) _).symm

/-! ## Coefficients, Bessel, and the complex form of the premise -/

/-- The real quadratic form `Σ_{i,j} A_ij z_i z_j`. -/
def rqf (A : Matrix Idx Idx ℝ) (z : Idx → ℝ) : ℝ := ∑ i : Idx, ∑ j : Idx, A i j * z i * z j

/-- The moments `m_ix(w) = ∫_Q ⟨L_ix, w ∘ lp⟩` (componentwise `∫ L_ix,k · w_k ∘ lp`). -/
def momC (ξ₀ a θ₀ b : ℝ) (m₁ m₂ : ℕ) (w : Point → Idx → ℂ) (ix : Fin (cellDim m₁ m₂)) : ℂ :=
  ∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b),
    ∑ i : Idx, ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ) * w (lp q) i

/-- `‖Yᵀ m‖² = Σ_j |Σ_ix Y_ix,j m_ix|²`. -/
def obsSq {n r : ℕ} (Y : Matrix (Fin n) (Fin r) ℝ) (m : Fin n → ℂ) : ℝ :=
  ∑ j : Fin r, ‖∑ ix : Fin n, (Y ix j : ℂ) * m ix‖ ^ 2

lemma intQ_of_cont {E : Type*} [NormedAddCommGroup E] {ξ₀ a θ₀ b : ℝ} {f : ℝ × ℝ → E}
    (hf : Continuous f) : IntegrableOn f (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) :=
  (BM.of_continuous (isCompact_Icc.prod isCompact_Icc) hf).integrableOn
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

/-- `∫_Q ⟨L_ix, Σ d_jx L_jx⟩ = |Q| d_ix`. -/
lemma int_L_comb {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ 7) (hm₂ : m₂ ≤ 7) {ξ₀ a θ₀ b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (ix : Fin (cellDim m₁ m₂)) (d : Fin (cellDim m₁ m₂) → ℂ) :
    ∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b), ∑ i : Idx, ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ) *
      ∑ jx, d jx * ((cellL ξ₀ a θ₀ b m₁ m₂ jx q i : ℝ) : ℂ) = ((a * b : ℝ) : ℂ) * d ix := by
  have e : ∀ q, ∑ i : Idx, ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ) *
      ∑ jx, d jx * ((cellL ξ₀ a θ₀ b m₁ m₂ jx q i : ℝ) : ℂ) =
      ∑ jx, d jx * ((∑ i : Idx, cellL ξ₀ a θ₀ b m₁ m₂ ix q i * cellL ξ₀ a θ₀ b m₁ m₂ jx q i : ℝ) : ℂ) :=
    fun q => by
      simp only [Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun jx _ => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_finsetSum]
  swap
  · intro jx _
    exact intQ_of_cont (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun i _ =>
        (continuous_cellL _ _ _ _ _ _ ix i).mul (continuous_cellL _ _ _ _ _ _ jx i))))
  simp_rw [integral_const_mul, integral_complex_ofReal, cellL_orth hm₁ hm₂ ha hb]
  simp only [mul_ite, mul_one, mul_zero, Complex.ofReal_mul]
  rw [Finset.sum_congr rfl fun x _ => (apply_ite (fun y : ℝ => d x * (y : ℂ)) (ix = x) (a * b) 0)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  ring

lemma nsq_eq_sum (z : Idx → ℂ) : (nsq z : ℂ) = ∑ i : Idx, conj (z i) * z i := by
  simp only [nsq, Complex.ofReal_sum, Complex.ofReal_pow, Complex.conj_mul']

/-- `∫_Q |Σ c_ix L_ix|² = |Q| Σ |c_ix|²`. -/
lemma int_nsq_comb {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ 7) (hm₂ : m₂ ≤ 7) {ξ₀ a θ₀ b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (c : Fin (cellDim m₁ m₂) → ℂ) :
    ∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b),
      nsq (fun i => ∑ ix, c ix * ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ)) =
        (a * b) * ∑ ix, ‖c ix‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [nsq_eq_sum]
  have e : ∀ q, ∑ i : Idx, conj (∑ ix, c ix * ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ)) *
      ∑ jx, c jx * ((cellL ξ₀ a θ₀ b m₁ m₂ jx q i : ℝ) : ℂ) =
      ∑ ix, conj (c ix) * ∑ i : Idx, ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ) *
        ∑ jx, c jx * ((cellL ξ₀ a θ₀ b m₁ m₂ jx q i : ℝ) : ℂ) := fun q => by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ix _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  have hcont : ∀ ix, Continuous fun q => ∑ i : Idx, ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ) *
      ∑ jx, c jx * ((cellL ξ₀ a θ₀ b m₁ m₂ jx q i : ℝ) : ℂ) := fun ix =>
    continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp (continuous_cellL _ _ _ _ _ _ ix i)).mul
        (continuous_finsetSum _ fun jx _ => continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_cellL _ _ _ _ _ _ jx i)))
  rw [integral_finsetSum]
  swap
  · intro ix _; exact intQ_of_cont (continuous_const.mul (hcont ix))
  simp_rw [integral_const_mul, int_L_comb hm₁ hm₂ ha hb]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ix _ => ?_
  rw [← Complex.conj_mul' (c ix)]
  ring

/-- The form on a complex vector is the form on its real part plus the form on its imaginary part. -/
lemma qf_eq_re_im (A : Matrix Idx Idx ℝ) (z : Idx → ℂ) :
    qf A z = rqf A (fun i => (z i).re) + rqf A (fun i => (z i).im) := by
  simp only [qf, rqf, Fin.sum_univ_two, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- The premise (ii), stated for real coefficients, extends to complex ones (real and imaginary
parts). -/
lemma prem_complex {m₁ m₂ : ℕ} {ξ₀ a θ₀ b : ℝ} {G : ℝ × ℝ → Matrix Idx Idx ℝ}
    (hG : ∀ i j, BM (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) (fun q => G q i j)) {r : ℕ}
    (Y : Matrix (Fin (cellDim m₁ m₂)) (Fin r) ℝ) {A cst : ℝ}
    (hprem : ∀ c : Fin (cellDim m₁ m₂) → ℝ, ∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b),
      rqf (G q) (fun i => ∑ ix, c ix * cellL ξ₀ a θ₀ b m₁ m₂ ix q i) ≤
        A * (A * ∑ j, (∑ ix, Y ix j * c ix) ^ 2 + cst * ∑ ix, c ix ^ 2))
    (c : Fin (cellDim m₁ m₂) → ℂ) :
    ∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b),
      qf (G q) (fun i => ∑ ix, c ix * ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ)) ≤
        A * (A * obsSq Y c + cst * ∑ ix, ‖c ix‖ ^ 2) := by
  have hQc : IsCompact (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) := isCompact_Icc.prod isCompact_Icc
  have hint : ∀ c' : Fin (cellDim m₁ m₂) → ℝ, IntegrableOn
      (fun q => rqf (G q) (fun i => ∑ ix, c' ix * cellL ξ₀ a θ₀ b m₁ m₂ ix q i))
      (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) := fun c' => by
    have hz : ∀ i, BM (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b))
        (fun q => ∑ ix, c' ix * cellL ξ₀ a θ₀ b m₁ m₂ ix q i) := fun i =>
      BM.of_continuous hQc (continuous_finsetSum _ fun ix _ =>
        continuous_const.mul (continuous_cellL _ _ _ _ _ _ ix i))
    exact (BM.sum fun i => BM.sum fun j => ((hG i j).mul (hz i)).mul (hz j)).integrableOn
      hQc.measure_lt_top.ne
  have e : ∀ q, qf (G q) (fun i => ∑ ix, c ix * ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ)) =
      rqf (G q) (fun i => ∑ ix, (c ix).re * cellL ξ₀ a θ₀ b m₁ m₂ ix q i) +
      rqf (G q) (fun i => ∑ ix, (c ix).im * cellL ξ₀ a θ₀ b m₁ m₂ ix q i) := fun q => by
    rw [qf_eq_re_im]
    simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_add]
  simp_rw [e]
  rw [integral_add (hint _) (hint _)]
  have h1 := hprem fun ix => (c ix).re
  have h2 := hprem fun ix => (c ix).im
  have eo : obsSq Y c = ∑ j, (∑ ix, Y ix j * (c ix).re) ^ 2 + ∑ j, (∑ ix, Y ix j * (c ix).im) ^ 2 := by
    rw [obsSq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have ec : ∑ ix, ‖c ix‖ ^ 2 = ∑ ix, (c ix).re ^ 2 + ∑ ix, (c ix).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ix _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [eo, ec]
  linarith

/-- `Ñ` is bounded and measurable on a cell. -/
lemma BM_Ntil {ξ₀ a θ₀ b : ℝ} {N : Point → Matrix Idx Idx ℝ} (hNm : ∀ i j, Measurable fun x => N x i j)
    {C : ℝ} (hNb : ∀ x ∈ lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), ∀ i j, |N x i j| ≤ C)
    (i j : Idx) : BM (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) (fun q => Ntil N q i j) := by
  have hQm : MeasurableSet (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) :=
    measurableSet_Icc.prod measurableSet_Icc
  refine ⟨?_, exp (2 * (ξ₀ + a)) * C, ?_⟩
  · simp only [Ntil_apply]
    exact ((continuous_exp.comp (continuous_const.mul continuous_fst)).measurable.mul
      ((hNm i j).comp continuous_lp.measurable)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hQm] with q hq
    rw [Ntil_apply, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul (exp_le_exp.2 (by linarith [hq.1.2])) (hNb _ (mem_image_of_mem _ hq) i j)
      (abs_nonneg _) (exp_pos _).le

/-! ## The per-cell step -/

/-- **The per-cell step** (kind ≥ 1). For a cell `Q = [ξ₀, ξ₀+a] × [θ₀, θ₀+b]` inside the strip, the
premise (ii) for all real coefficient vectors (with `G = Ñ + τ⁻¹(Ñ - B)²`) gives
`∫_{lp Q} ⟨w, N w⟩ ≤ ‖Yᵀ m(w)‖² + cst e^{-2ξ₀} ∫_{lp Q} |w|² + (u+τ) max(a²/M₁, b²/M₂) ∫_{lp Q} |∇w|²`. -/
theorem cell_step {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ 7) (hm₂ : m₂ ≤ 7) {M₁ M₂ : ℝ}
    (h₁ : Poinc.ProjPoincare m₁ M₁) (h₂ : Poinc.ProjPoincare m₂ M₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {ξ₀ a θ₀ b : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ₀ : -π < θ₀) (hθ₁ : θ₀ + b ≤ π)
    {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w)
    {N : Point → Matrix Idx Idx ℝ} (hNm : ∀ i j, Measurable fun x => N x i j)
    (hNs : ∀ x i j, N x i j = N x j i) {C : ℝ}
    (hNb : ∀ x ∈ lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), ∀ i j, |N x i j| ≤ C)
    {B : Matrix Idx Idx ℝ} (hBs : ∀ i j, B i j = B j i) {τ u : ℝ} (hτ : 0 < τ) (huτ : 0 ≤ u + τ)
    (hu : ∀ q ∈ Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b), ∀ z : Idx → ℝ,
      rqf (Ntil N q) z ≤ u * ∑ i : Idx, z i ^ 2)
    {r : ℕ} (Y : Matrix (Fin (cellDim m₁ m₂)) (Fin r) ℝ) {cst : ℝ} (hcst : 0 ≤ cst)
    (hprem : ∀ c : Fin (cellDim m₁ m₂) → ℝ, ∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b),
      rqf (Ntil N q + τ⁻¹ • ((Ntil N q - B) * (Ntil N q - B)))
        (fun i => ∑ ix, c ix * cellL ξ₀ a θ₀ b m₁ m₂ ix q i) ≤
        (a * b) * ((a * b) * ∑ j, (∑ ix, Y ix j * c ix) ^ 2 + cst * ∑ ix, c ix ^ 2)) :
    ∫ x in lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), qf (N x) (w x) ≤
      obsSq Y (momC ξ₀ a θ₀ b m₁ m₂ w) +
      cst * exp (-(2 * ξ₀)) * (∫ x in lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), nsq (w x)) +
      (u + τ) * max (a ^ 2 / M₁) (b ^ 2 / M₂) *
        ∫ x in lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), gradSq w x := by
  have hQm : MeasurableSet (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hQs : Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b) ⊆ strip := fun q hq =>
    ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  obtain ⟨P, hPpoly, hPorth, hP3⟩ :=
    cell_ineq_spec h₁ h₂ hM₁ hM₂ ha hb hθ₀ hθ₁ hw hNm hNs hNb hBs hτ huτ hu
  obtain ⟨c, hc⟩ := cell_span hm₁ hm₂ (ξ₀ := ξ₀) (θ₀ := θ₀) ha hb hPpoly
  set Q := Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b) with hQ
  have hPc : ∀ k, Continuous (P k) := fun k => tensorPoly_continuous (hPpoly k)
  have hvc : ∀ k, Continuous fun q => w (lp q) k := fun k =>
    (continuous_apply k).comp (hw.continuous.comp continuous_lp)
  have hLc : ∀ ix i, Continuous fun q => ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ) := fun ix i =>
    Complex.continuous_ofReal.comp (continuous_cellL _ _ _ _ _ _ ix i)
  -- the moments are |Q| times the coefficients
  have hmom : ∀ ix, momC ξ₀ a θ₀ b m₁ m₂ w ix = ((a * b : ℝ) : ℂ) * c ix := by
    intro ix
    have hsplit : ∀ q, ∑ i : Idx, ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ) * w (lp q) i =
        ∑ i : Idx, ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ) *
          ∑ jx, c jx * ((cellL ξ₀ a θ₀ b m₁ m₂ jx q i : ℝ) : ℂ) +
        ∑ i : Idx, conj ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ) * (w (lp q) i - P i q) := by
      intro q
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hc q i, Complex.conj_ofReal]; ring
    unfold momC
    rw [integral_congr_ae (ae_of_all _ hsplit)]
    rw [integral_add, int_L_comb hm₁ hm₂ ha hb, integral_finsetSum, Finset.sum_eq_zero, add_zero]
    · intro i _; exact hPorth i _ (isTensorPoly_cellL ξ₀ a θ₀ b ix i)
    · intro i _
      exact intQ_of_cont ((Complex.continuous_conj.comp (hLc ix i)).mul ((hvc i).sub (hPc i)))
    · exact intQ_of_cont (continuous_finsetSum _ fun i _ => (hLc ix i).mul
        (continuous_finsetSum _ fun jx _ => continuous_const.mul (hLc jx i)))
    · exact intQ_of_cont (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_conj.comp (hLc ix i)).mul ((hvc i).sub (hPc i)))
  -- ∫_Q |P|² = |Q| Σ |c|²
  have hnP : ∫ q in Q, nsq (fun i => P i q) = (a * b) * ∑ ix, ‖c ix‖ ^ 2 := by
    have e : (fun q => nsq (fun i => P i q)) =
        fun q => nsq (fun i => ∑ ix, c ix * ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ)) :=
      funext fun q => congrArg nsq (funext fun i => hc q i)
    rw [e]; exact int_nsq_comb hm₁ hm₂ ha hb c
  -- Bessel: ∫_Q |P|² ≤ ∫_Q |v|²
  have hbes : ∫ q in Q, nsq (fun i => P i q) ≤ ∫ q in Q, nsq (w (lp q)) := by
    have hpt : ∀ q, nsq (w (lp q)) = nsq (fun i => P i q) + nsq (fun i => w (lp q) i - P i q) +
        2 * ∑ i : Idx, (conj (P i q) * (w (lp q) i - P i q)).re := by
      intro q
      simp only [nsq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
      ring
    have hcr : ∀ i, Continuous fun q => conj (P i q) * (w (lp q) i - P i q) := fun i =>
      (Complex.continuous_conj.comp (hPc i)).mul ((hvc i).sub (hPc i))
    have hnc : ∀ f : ℝ × ℝ → Idx → ℂ, (∀ i, Continuous fun q => f q i) →
        Continuous fun q => nsq (f q) := fun f hf =>
      continuous_finsetSum _ fun i _ => ((hf i).norm).pow 2
    have i1 : IntegrableOn (fun q => nsq (fun i => P i q)) Q := intQ_of_cont (hnc _ hPc)
    have i2 : IntegrableOn (fun q => nsq (fun i => w (lp q) i - P i q)) Q :=
      intQ_of_cont (hnc _ fun i => (hvc i).sub (hPc i))
    have i3 : IntegrableOn (fun q => 2 * ∑ i : Idx, (conj (P i q) * (w (lp q) i - P i q)).re) Q :=
      intQ_of_cont (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        Complex.continuous_re.comp (hcr i)))
    have h0 : ∫ q in Q, 2 * ∑ i : Idx, (conj (P i q) * (w (lp q) i - P i q)).re = 0 := by
      rw [integral_const_mul, integral_finsetSum, Finset.sum_eq_zero, mul_zero]
      · intro i _
        have hc' := Complex.reCLM.integral_comp_comm (intQ_of_cont (ξ₀ := ξ₀) (a := a) (θ₀ := θ₀) (b := b) (hcr i))
        simp only [Complex.reCLM_apply] at hc'
        rw [hc', hPorth i (P i) (hPpoly i), Complex.zero_re]
      · intro i _; exact intQ_of_cont (Complex.continuous_re.comp (hcr i))
    have i12 : IntegrableOn (fun q => nsq (fun i => P i q) + nsq (fun i => w (lp q) i - P i q)) Q :=
      i1.add i2
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add i12 i3, integral_add i1 i2, h0]
    have : 0 ≤ ∫ q in Q, nsq (fun i => w (lp q) i - P i q) :=
      integral_nonneg fun q => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  -- ∫_Q |v|² ≤ e^{-2ξ₀} ∫_{lp Q} |w|²
  have hF4 : ∫ q in Q, nsq (w (lp q)) ≤ exp (-(2 * ξ₀)) * ∫ x in lp '' Q, nsq (w x) := by
    have hnc : Continuous fun q => nsq (w (lp q)) :=
      continuous_finsetSum _ fun i _ => ((hvc i).norm).pow 2
    rw [integral_image_lp hQm hQs, ← integral_const_mul]
    refine setIntegral_mono_on (intQ_of_cont hnc)
      (intQ_of_cont (continuous_const.mul ((continuous_exp.comp
        (continuous_const.mul continuous_fst)).mul hnc))) hQm fun q hq => ?_
    simp only [smul_eq_mul]
    have h1 : 1 ≤ exp (-(2 * ξ₀)) * exp (2 * q.1) := by
      rw [← exp_add]; exact one_le_exp (by linarith [hq.1.1])
    have h0 : 0 ≤ nsq (w (lp q)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc nsq (w (lp q)) = 1 * nsq (w (lp q)) := (one_mul _).symm
      _ ≤ (exp (-(2 * ξ₀)) * exp (2 * q.1)) * nsq (w (lp q)) := mul_le_mul_of_nonneg_right h1 h0
      _ = _ := by ring
  -- the premise in complex form
  have hG : ∀ i j, BM Q (fun q => (Ntil N q + τ⁻¹ • ((Ntil N q - B) * (Ntil N q - B))) i j) := by
    intro i j
    have hNt := BM_Ntil hNm hNb
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, smul_eq_mul]
    exact (hNt i j).add ((BM.const τ⁻¹).mul (BM.sum fun k =>
      ((hNt i k).sub (BM.const (B i k))).mul ((hNt k j).sub (BM.const (B k j)))))
  have h5 := prem_complex hG Y hprem c
  rw [← hQ] at h5
  have hqf : ∫ q in Q, qf (Ntil N q + τ⁻¹ • ((Ntil N q - B) * (Ntil N q - B))) (fun k => P k q) =
      ∫ q in Q, qf (Ntil N q + τ⁻¹ • ((Ntil N q - B) * (Ntil N q - B)))
        (fun i => ∑ ix, c ix * ((cellL ξ₀ a θ₀ b m₁ m₂ ix q i : ℝ) : ℂ)) := by
    congr 1; funext q; congr 1; funext i; exact hc q i
  have hobs : obsSq Y (momC ξ₀ a θ₀ b m₁ m₂ w) = (a * b) * ((a * b) * obsSq Y c) := by
    unfold obsSq
    simp_rw [hmom]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∑ ix, (Y ix j : ℂ) * (((a * b : ℝ) : ℂ) * c ix) =
        ((a * b : ℝ) : ℂ) * ∑ ix, (Y ix j : ℂ) * c ix := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ix _ => by ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hfin : (a * b) * (cst * ∑ ix, ‖c ix‖ ^ 2) ≤
      cst * exp (-(2 * ξ₀)) * ∫ x in lp '' Q, nsq (w x) := by
    have := mul_le_mul_of_nonneg_left (hbes.trans hF4) hcst
    rw [hnP] at this
    linarith
  rw [hqf] at hP3
  rw [hobs]
  linarith

/-- **The per-cell step, kind 0**: if `⟨z, Ñ z⟩ ≤ 0` on the cell for real `z`, the cell contributes `≤ 0`. -/
theorem cell_step0 {ξ₀ a θ₀ b : ℝ} (hθ₀ : -π < θ₀) (hθ₁ : θ₀ + b ≤ π)
    {N : Point → Matrix Idx Idx ℝ} (w : Point → Idx → ℂ)
    (h0 : ∀ q ∈ Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b), ∀ z : Idx → ℝ, rqf (Ntil N q) z ≤ 0) :
    ∫ x in lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), qf (N x) (w x) ≤ 0 := by
  have hQm : MeasurableSet (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hQs : Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b) ⊆ strip := fun q hq =>
    ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  rw [integral_image_lp hQm hQs]
  refine setIntegral_nonpos hQm fun q hq => ?_
  have e : exp (2 * q.1) • qf (N (lp q)) (w (lp q)) = qf (Ntil N q) (w (lp q)) := by
    rw [Ntil, qf_smul, smul_eq_mul]
  rw [e]
  have := qf_le_of_real (A := Ntil N q) (u := 0) (fun z => by rw [zero_mul]; exact h0 q hq z) (w (lp q))
  linarith

/-! ## The cover of a rectangle by the cells of a grid -/

/-- A cell as a box of grid indices: elements `[i0, i1) × [j0, j1)`. -/
structure CellBox where
  i0 : ℕ
  i1 : ℕ
  j0 : ℕ
  j1 : ℕ

/-- The element `(i, j)` lies in the box. -/
def CellBox.Mem (B : CellBox) (i j : ℕ) : Prop := B.i0 ≤ i ∧ i < B.i1 ∧ B.j0 ≤ j ∧ j < B.j1

instance (B : CellBox) (i j : ℕ) : Decidable (B.Mem i j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The rectangle `[bx i0, bx i1] × [bt j0, bt j1]` of a box. -/
def cellRect (bx bt : ℕ → ℝ) (B : CellBox) : Set (ℝ × ℝ) :=
  Icc (bx B.i0) (bx B.i1) ×ˢ Icc (bt B.j0) (bt B.j1)

lemma mono_of_succ (b : ℕ → ℝ) {n : ℕ} (h : ∀ i < n, b i < b (i + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) : b i ≤ b j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega)).le

section cover
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma null_vert (x : ℝ) (T : Set ℝ) : (volume : Measure (ℝ × ℝ)) ({x} ×ˢ T) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

lemma null_horiz (S : Set ℝ) (y : ℝ) : (volume : Measure (ℝ × ℝ)) (S ×ˢ {y}) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

lemma split_x {T : Set ℝ} (hT : MeasurableSet T) {x0 x1 x2 : ℝ} (h01 : x0 ≤ x1) (h12 : x1 ≤ x2)
    {f : ℝ × ℝ → E} (hf : IntegrableOn f (Icc x0 x2 ×ˢ T)) :
    ∫ q in Icc x0 x2 ×ˢ T, f q = (∫ q in Icc x0 x1 ×ˢ T, f q) + ∫ q in Icc x1 x2 ×ˢ T, f q := by
  have hu : Icc x0 x2 ×ˢ T = (Icc x0 x1 ×ˢ T) ∪ (Icc x1 x2 ×ˢ T) := by
    rw [← Set.union_prod, Icc_union_Icc_eq_Icc h01 h12]
  rw [hu] at hf ⊢
  refine setIntegral_union₀ ?_ (measurableSet_Icc.prod hT).nullMeasurableSet
    (hf.mono_set subset_union_left) (hf.mono_set subset_union_right)
  refine measure_mono_null ?_ (null_vert x1 T)
  rintro q ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
  exact ⟨mem_singleton_iff.2 (le_antisymm h1.2 h3.1), h2⟩

lemma split_y {S : Set ℝ} (hS : MeasurableSet S) {y0 y1 y2 : ℝ} (h01 : y0 ≤ y1) (h12 : y1 ≤ y2)
    {f : ℝ × ℝ → E} (hf : IntegrableOn f (S ×ˢ Icc y0 y2)) :
    ∫ q in S ×ˢ Icc y0 y2, f q = (∫ q in S ×ˢ Icc y0 y1, f q) + ∫ q in S ×ˢ Icc y1 y2, f q := by
  have hu : S ×ˢ Icc y0 y2 = (S ×ˢ Icc y0 y1) ∪ (S ×ˢ Icc y1 y2) := by
    rw [← Set.prod_union, Icc_union_Icc_eq_Icc h01 h12]
  rw [hu] at hf ⊢
  refine setIntegral_union₀ ?_ (hS.prod measurableSet_Icc).nullMeasurableSet
    (hf.mono_set subset_union_left) (hf.mono_set subset_union_right)
  refine measure_mono_null ?_ (null_horiz S y1)
  rintro q ⟨⟨h1, h2⟩, ⟨-, h4⟩⟩
  exact ⟨h1, mem_singleton_iff.2 (le_antisymm h2.2 h4.1)⟩

lemma tele_x (b : ℕ → ℝ) {n : ℕ} (hb : ∀ i < n, b i < b (i + 1)) {T : Set ℝ} (hT : MeasurableSet T)
    {i0 i1 : ℕ} (h01 : i0 ≤ i1) (h1n : i1 ≤ n) {f : ℝ × ℝ → E}
    (hf : IntegrableOn f (Icc (b i0) (b i1) ×ˢ T)) :
    ∫ q in Icc (b i0) (b i1) ×ˢ T, f q =
      ∑ i ∈ Finset.Ico i0 i1, ∫ q in Icc (b i) (b (i + 1)) ×ˢ T, f q := by
  induction i1, h01 using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, Icc_self]
    exact setIntegral_measure_zero _ (null_vert _ T)
  | succ i1 h01 ih =>
    have hm1 := mono_of_succ b hb h01 (by omega)
    have hm2 := (hb i1 (by omega)).le
    rw [split_x hT hm1 hm2 hf, Finset.sum_Ico_succ_top h01,
      ih (by omega) (hf.mono_set (prod_mono (Icc_subset_Icc le_rfl hm2) subset_rfl))]

lemma tele_y (b : ℕ → ℝ) {n : ℕ} (hb : ∀ j < n, b j < b (j + 1)) {S : Set ℝ} (hS : MeasurableSet S)
    {j0 j1 : ℕ} (h01 : j0 ≤ j1) (h1n : j1 ≤ n) {f : ℝ × ℝ → E}
    (hf : IntegrableOn f (S ×ˢ Icc (b j0) (b j1))) :
    ∫ q in S ×ˢ Icc (b j0) (b j1), f q =
      ∑ j ∈ Finset.Ico j0 j1, ∫ q in S ×ˢ Icc (b j) (b (j + 1)), f q := by
  induction j1, h01 using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, Icc_self]
    exact setIntegral_measure_zero _ (null_horiz S _)
  | succ j1 h01 ih =>
    have hm1 := mono_of_succ b hb h01 (by omega)
    have hm2 := (hb j1 (by omega)).le
    rw [split_y hS hm1 hm2 hf, Finset.sum_Ico_succ_top h01,
      ih (by omega) (hf.mono_set (prod_mono subset_rfl (Icc_subset_Icc le_rfl hm2)))]

/-- A grid rectangle is the sum of its elements. -/
lemma rect_sum (bx bt : ℕ → ℝ) {nx nt : ℕ} (hbx : ∀ i < nx, bx i < bx (i + 1))
    (hbt : ∀ j < nt, bt j < bt (j + 1)) {i0 i1 j0 j1 : ℕ} (hi : i0 ≤ i1) (hin : i1 ≤ nx)
    (hj : j0 ≤ j1) (hjn : j1 ≤ nt) {f : ℝ × ℝ → E}
    (hf : IntegrableOn f (Icc (bx i0) (bx i1) ×ˢ Icc (bt j0) (bt j1))) :
    ∫ q in Icc (bx i0) (bx i1) ×ˢ Icc (bt j0) (bt j1), f q =
      ∑ i ∈ Finset.Ico i0 i1, ∑ j ∈ Finset.Ico j0 j1,
        ∫ q in Icc (bx i) (bx (i + 1)) ×ˢ Icc (bt j) (bt (j + 1)), f q := by
  rw [tele_x bx hbx measurableSet_Icc hi hin hf]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [Finset.mem_Ico] at hi'
  refine tele_y bt hbt measurableSet_Icc hj hjn (hf.mono_set (prod_mono ?_ subset_rfl))
  exact Icc_subset_Icc (mono_of_succ bx hbx hi'.1 (by omega))
    (mono_of_succ bx hbx (by omega : i + 1 ≤ i1) hin)

lemma box_sum {M : Type*} [AddCommMonoid M] (B : CellBox) {nx nt : ℕ} (hi : B.i1 ≤ nx)
    (hj : B.j1 ≤ nt) (g : ℕ → ℕ → M) :
    ∑ i ∈ Finset.Ico B.i0 B.i1, ∑ j ∈ Finset.Ico B.j0 B.j1, g i j =
      ∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range nt, if B.Mem i j then g i j else 0 := by
  have hrow : ∀ i, (∑ j ∈ Finset.range nt, if B.Mem i j then g i j else 0) =
      if B.i0 ≤ i ∧ i < B.i1 then ∑ j ∈ Finset.Ico B.j0 B.j1, g i j else 0 := by
    intro i
    by_cases h : B.i0 ≤ i ∧ i < B.i1
    · rw [if_pos h, ← Finset.sum_filter]
      have : (Finset.range nt).filter (fun j => B.Mem i j) = Finset.Ico B.j0 B.j1 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, CellBox.Mem]; omega
      rw [this]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun j _ => if_neg fun hm => h ⟨hm.1, hm.2.1⟩
  simp_rw [hrow]
  rw [← Finset.sum_filter]
  have : (Finset.range nx).filter (fun i => B.i0 ≤ i ∧ i < B.i1) = Finset.Ico B.i0 B.i1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this]

variable [CompleteSpace E]

/-- **The cover.** Cells that cover each grid element exactly once give
`∫_R f = Σ_cells ∫_{Q_cell} f` over the grid rectangle `R` (`f` integrable on `R`). -/
theorem grid_cover {nx nt nc : ℕ} (bx bt : ℕ → ℝ) (hbx : ∀ i < nx, bx i < bx (i + 1))
    (hbt : ∀ j < nt, bt j < bt (j + 1)) (box : Fin nc → CellBox)
    (hbox : ∀ c, (box c).i0 < (box c).i1 ∧ (box c).i1 ≤ nx ∧ (box c).j0 < (box c).j1 ∧
      (box c).j1 ≤ nt)
    (hcover : ∀ i < nx, ∀ j < nt, (Finset.univ.filter fun c => (box c).Mem i j).card = 1)
    {f : ℝ × ℝ → E} (hf : IntegrableOn f (Icc (bx 0) (bx nx) ×ˢ Icc (bt 0) (bt nt))) :
    ∫ q in Icc (bx 0) (bx nx) ×ˢ Icc (bt 0) (bt nt), f q =
      ∑ c, ∫ q in cellRect bx bt (box c), f q := by
  set g : ℕ → ℕ → E := fun i j => ∫ q in Icc (bx i) (bx (i + 1)) ×ˢ Icc (bt j) (bt (j + 1)), f q
  have hcell : ∀ c, ∫ q in cellRect bx bt (box c), f q =
      ∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range nt, if (box c).Mem i j then g i j else 0 := by
    intro c
    obtain ⟨h1, h2, h3, h4⟩ := hbox c
    rw [cellRect, rect_sum bx bt hbx hbt h1.le h2 h3.le h4, box_sum (box c) h2 h4]
    refine hf.mono_set (prod_mono (Icc_subset_Icc ?_ ?_) (Icc_subset_Icc ?_ ?_))
    · exact mono_of_succ bx hbx (Nat.zero_le _) (by omega)
    · exact mono_of_succ bx hbx (le_refl _) h2 |>.trans (mono_of_succ bx hbx h2 le_rfl)
    · exact mono_of_succ bt hbt (Nat.zero_le _) (by omega)
    · exact mono_of_succ bt hbt h4 le_rfl
  rw [rect_sum bx bt hbx hbt (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl hf,
    ← Finset.range_eq_Ico, ← Finset.range_eq_Ico]
  calc ∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range nt, g i j
      = ∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range nt, ∑ c,
          (if (box c).Mem i j then g i j else 0) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.sum_filter, Finset.sum_const,
          hcover i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj), one_smul]
    _ = ∑ i ∈ Finset.range nx, ∑ c, ∑ j ∈ Finset.range nt,
          (if (box c).Mem i j then g i j else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c, ∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range nt,
          (if (box c).Mem i j then g i j else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => (hcell c).symm

/-- **The cover**, in the form of the spec: over `lp` images (`f` given integrable in `(ξ, θ)` with the
Jacobian `e^{2ξ}`; the angles stay in `(-π, π]`). -/
theorem grid_cover_lp {nx nt nc : ℕ} (bx bt : ℕ → ℝ) (hbx : ∀ i < nx, bx i < bx (i + 1))
    (hbt : ∀ j < nt, bt j < bt (j + 1)) (hbt0 : -π < bt 0) (hbtn : bt nt ≤ π)
    (box : Fin nc → CellBox)
    (hbox : ∀ c, (box c).i0 < (box c).i1 ∧ (box c).i1 ≤ nx ∧ (box c).j0 < (box c).j1 ∧
      (box c).j1 ≤ nt)
    (hcover : ∀ i < nx, ∀ j < nt, (Finset.univ.filter fun c => (box c).Mem i j).card = 1)
    {f : Point → E}
    (hf : IntegrableOn (fun q : ℝ × ℝ => exp (2 * q.1) • f (lp q))
      (Icc (bx 0) (bx nx) ×ˢ Icc (bt 0) (bt nt))) :
    ∫ x in lp '' (Icc (bx 0) (bx nx) ×ˢ Icc (bt 0) (bt nt)), f x =
      ∑ c, ∫ x in lp '' cellRect bx bt (box c), f x := by
  rw [integral_image_lp (measurableSet_Icc.prod measurableSet_Icc)
    (fun q hq => ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩),
    grid_cover bx bt hbx hbt box hbox hcover hf]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨-, -, h3, h4⟩ := hbox c
  have l0 := mono_of_succ bt hbt (Nat.zero_le (box c).j0) (by omega)
  have l1 := mono_of_succ bt hbt h4 le_rfl
  rw [integral_image_lp (S := cellRect bx bt (box c)) (measurableSet_Icc.prod measurableSet_Icc)
    (fun q hq => ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩)]

end cover

/-! ## Integrability on the upper half-strip -/

lemma norm_lp_ge (q : ℝ × ℝ) : exp q.1 / 2 ≤ ‖lp q‖ := by
  by_contra h
  push_neg at h
  have h1 : |exp q.1 * cos q.2| < exp q.1 / 2 := by
    have := norm_fst_le (lp q); rw [Real.norm_eq_abs] at this; exact this.trans_lt h
  have h2 : |exp q.1 * sin q.2| < exp q.1 / 2 := by
    have := norm_snd_le (lp q); rw [Real.norm_eq_abs] at this; exact this.trans_lt h
  have s1 := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
  have s2 := sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2
  have e : (exp q.1 * cos q.2) ^ 2 + (exp q.1 * sin q.2) ^ 2 = exp q.1 ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  have hp : 0 < exp q.1 ^ 2 := by positivity
  nlinarith

/-- A bounded measurable function vanishing outside a ball, pulled back by `lp` with the Jacobian
`e^{2ξ}`, is integrable on `[0, ∞) × [0, π]`. -/
lemma intlp {g : Point → ℝ} (hg : Measurable g) {Cg ρ : ℝ} (hb : ∀ x, |g x| ≤ Cg)
    (hz : ∀ x, ρ < ‖x‖ → g x = 0) :
    IntegrableOn (fun q : ℝ × ℝ => exp (2 * q.1) * g (lp q)) (Ici 0 ×ˢ Icc 0 π) := by
  set Ξ := Real.log (2 * (|ρ| + 1)) with hΞ
  have hKc : IsCompact (Icc 0 Ξ ×ˢ Icc 0 π) := isCompact_Icc.prod isCompact_Icc
  have hFm : Measurable fun q : ℝ × ℝ => exp (2 * q.1) * g (lp q) :=
    (continuous_exp.comp (continuous_const.mul continuous_fst)).measurable.mul
      (hg.comp continuous_lp.measurable)
  have hint : IntegrableOn (fun q : ℝ × ℝ => exp (2 * q.1) * g (lp q)) (Icc 0 Ξ ×ˢ Icc 0 π) := by
    refine BM.integrableOn ⟨hFm.aestronglyMeasurable, exp (2 * Ξ) * Cg, ?_⟩ hKc.measure_lt_top.ne
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul (exp_le_exp.2 (by linarith [hq.1.2])) (hb _) (abs_nonneg _) (exp_pos _).le
  refine hint.of_forall_sdiff_eq_zero (measurableSet_Ici.prod measurableSet_Icc) fun q hq => ?_
  have hq1 : Ξ < q.1 := by
    by_contra h'
    push_neg at h'
    exact hq.2 ⟨⟨hq.1.1, h'⟩, hq.1.2⟩
  have hρ : ρ < ‖lp q‖ := by
    have h2 : 2 * (|ρ| + 1) < exp q.1 := by
      rw [← exp_log (by positivity : (0 : ℝ) < 2 * (|ρ| + 1))]
      exact exp_lt_exp.2 hq1
    have := norm_lp_ge q
    linarith [le_abs_self ρ]
  simp only [hz _ hρ, mul_zero]

/-- `|⟨z, A z⟩| ≤ 4 C W²` when `|A_ij| ≤ C`, `|z_k| ≤ W`. -/
lemma abs_qf_le {A : Matrix Idx Idx ℝ} {z : Idx → ℂ} {C W : ℝ} (hA : ∀ i j, |A i j| ≤ C)
    (hz : ∀ k, ‖z k‖ ≤ W) : |qf A z| ≤ 4 * (C * (W * W)) := by
  have hW : 0 ≤ W := (norm_nonneg _).trans (hz 0)
  have ht : ∀ i j, |A i j * (conj (z i) * z j).re| ≤ C * (W * W) := fun i j => by
    rw [abs_mul]
    refine mul_le_mul (hA i j) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hA i j))
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hz i) (hz j) (norm_nonneg _) hW
  simp only [qf, Fin.sum_univ_two]
  have a1 := abs_le.1 (ht 0 0)
  have a2 := abs_le.1 (ht 0 1)
  have a3 := abs_le.1 (ht 1 0)
  have a4 := abs_le.1 (ht 1 1)
  exact abs_le.2 ⟨by linarith [a1.1, a2.1, a3.1, a4.1], by linarith [a1.2, a2.2, a3.2, a4.2]⟩

lemma exists_rad_support {w : Point → Idx → ℂ} (hws : HasCompactSupport w) :
    ∃ ρ : ℝ, ∀ x, ρ < ‖x‖ → x ∉ tsupport w := by
  obtain ⟨ρ, hρ⟩ := hws.isBounded.subset_closedBall 0
  refine ⟨ρ, fun x hx hm => ?_⟩
  have := hρ hm
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

lemma intlp_qf {N : Point → Matrix Idx Idx ℝ} (hNm : ∀ i j, Measurable fun x => N x i j) {C : ℝ}
    (hNb : ∀ x i j, |N x i j| ≤ C) {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w)
    (hws : HasCompactSupport w) :
    IntegrableOn (fun q : ℝ × ℝ => exp (2 * q.1) * qf (N (lp q)) (w (lp q))) (Ici 0 ×ˢ Icc 0 π) := by
  obtain ⟨ρ, hρ⟩ := exists_rad_support hws
  obtain ⟨W, hW⟩ := hw.continuous.bounded_above_of_compact_support hws
  have hwc : ∀ k, Continuous fun x => w x k := fun k => (continuous_apply k).comp hw.continuous
  refine intlp (Cg := 4 * (C * (W * W))) (ρ := ρ) ?_ (fun x => abs_qf_le (hNb x)
    (fun k => (norm_le_pi_norm (w x) k).trans (hW x))) (fun x hx => ?_)
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hNm i j).mul (Complex.continuous_re.comp
        ((Complex.continuous_conj.comp (hwc i)).mul (hwc j))).measurable
  · have h0 : w x = 0 := image_eq_zero_of_notMem_tsupport (hρ x hx)
    simp [qf, h0]

lemma intlp_nsq {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w) (hws : HasCompactSupport w) :
    IntegrableOn (fun q : ℝ × ℝ => exp (2 * q.1) * nsq (w (lp q))) (Ici 0 ×ˢ Icc 0 π) := by
  obtain ⟨ρ, hρ⟩ := exists_rad_support hws
  obtain ⟨W, hW⟩ := hw.continuous.bounded_above_of_compact_support hws
  have hwc : ∀ k, Continuous fun x => w x k := fun k => (continuous_apply k).comp hw.continuous
  refine intlp (g := fun x => nsq (w x)) (Cg := 2 * (W * W)) (ρ := ρ) ?_ (fun x => ?_) (fun x hx => ?_)
  · exact (continuous_finsetSum _ fun k _ => ((hwc k).norm).pow 2).measurable
  · have hk : ∀ k, ‖w x k‖ ≤ W := fun k => (norm_le_pi_norm (w x) k).trans (hW x)
    have h0 : 0 ≤ nsq (w x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_of_nonneg h0]
    simp only [nsq, Fin.sum_univ_two]
    have := hk 0; have := hk 1
    nlinarith [norm_nonneg (w x 0), norm_nonneg (w x 1)]
  · have h0 : w x = 0 := image_eq_zero_of_notMem_tsupport (hρ x hx)
    simp [nsq, h0]

lemma intlp_grad {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w)
    (hws : HasCompactSupport w) :
    IntegrableOn (fun q : ℝ × ℝ => exp (2 * q.1) * gradSq w (lp q)) (Ici 0 ×ˢ Icc 0 π) := by
  obtain ⟨ρ, hρ⟩ := exists_rad_support hws
  refine intlp (g := gradSq w) (Cg := 4 * ((K : ℝ) * K)) (ρ := ρ) ?_ (fun x => ?_) (fun x hx => ?_)
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (((measurable_pi_apply k).comp (measurable_fderiv_apply_const ℝ w (axis i))).norm).pow_const 2
  · have hk : ∀ i k, ‖partialD i w x k‖ ≤ K := fun i k => norm_partialD_le hw i k x
    have h0 : 0 ≤ gradSq w x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_of_nonneg h0]
    simp only [gradSq, Fin.sum_univ_two]
    have h00 := hk 0 0; have h01 := hk 0 1; have h10 := hk 1 0; have h11 := hk 1 1
    nlinarith [norm_nonneg (partialD 0 w x 0), norm_nonneg (partialD 0 w x 1),
      norm_nonneg (partialD 1 w x 0), norm_nonneg (partialD 1 w x 1)]
  · have h0 : fderiv ℝ w x = 0 := fderiv_of_notMem_tsupport ℝ (hρ x hx)
    simp [gradSq, partialD, h0]

/-! ## Assembly over the upper half of the exterior domain -/

/-- The certified data of a kind-≥1 cell (program: `mx`, `mt`, the Poincaré constants, `d`, `τ`,
`B`, `Y` with its `r` columns, `cost + price`). -/
structure CellCert where
  m₁ : ℕ
  m₂ : ℕ
  M₁ : ℝ
  M₂ : ℝ
  u : ℝ
  τ : ℝ
  B : Matrix Idx Idx ℝ
  r : ℕ
  Y : Matrix (Fin (cellDim m₁ m₂)) (Fin r) ℝ
  cst : ℝ

/-- The hypotheses of `cell_step` for the cell `[ξ₀, ξ₀+a] × [θ₀, θ₀+b]`, with the budget
`(u+τ) max(a²/M₁, b²/M₂) ≤ lim` and `cst e^{-2ξ₀} ≤ Γ`. -/
structure CellCert.Valid (Z : CellCert) (N : Point → Matrix Idx Idx ℝ) (ξ₀ a θ₀ b lim Γ : ℝ) :
    Prop where
  hm₁ : Z.m₁ ≤ 7
  hm₂ : Z.m₂ ≤ 7
  pp₁ : Poinc.ProjPoincare Z.m₁ Z.M₁
  pp₂ : Poinc.ProjPoincare Z.m₂ Z.M₂
  hM₁ : 0 < Z.M₁
  hM₂ : 0 < Z.M₂
  hτ : 0 < Z.τ
  huτ : 0 ≤ Z.u + Z.τ
  hBs : ∀ i j, Z.B i j = Z.B j i
  hcst : 0 ≤ Z.cst
  hu : ∀ q ∈ Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b), ∀ z : Idx → ℝ,
    rqf (Ntil N q) z ≤ Z.u * ∑ i : Idx, z i ^ 2
  prem : ∀ c : Fin (cellDim Z.m₁ Z.m₂) → ℝ, ∫ q in Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b),
    rqf (Ntil N q + Z.τ⁻¹ • ((Ntil N q - Z.B) * (Ntil N q - Z.B)))
      (fun i => ∑ ix, c ix * cellL ξ₀ a θ₀ b Z.m₁ Z.m₂ ix q i) ≤
      (a * b) * ((a * b) * ∑ j, (∑ ix, Z.Y ix j * c ix) ^ 2 + Z.cst * ∑ ix, c ix ^ 2)
  budget : (Z.u + Z.τ) * max (a ^ 2 / Z.M₁) (b ^ 2 / Z.M₂) ≤ lim
  gam : Z.cst * exp (-(2 * ξ₀)) ≤ Γ

/-- `ξ₀ = bx i0`, `a = bx i1 - bx i0`, `θ₀ = bt j0`, `b = bt j1 - bt j0` of a box. -/
def boxXi (bx : ℕ → ℝ) (B : CellBox) : ℝ := bx B.i0
def boxA (bx : ℕ → ℝ) (B : CellBox) : ℝ := bx B.i1 - bx B.i0
def boxTh (bt : ℕ → ℝ) (B : CellBox) : ℝ := bt B.j0
def boxB (bt : ℕ → ℝ) (B : CellBox) : ℝ := bt B.j1 - bt B.j0

lemma cellRect_eq (bx bt : ℕ → ℝ) (B : CellBox) :
    cellRect bx bt B = Icc (boxXi bx B) (boxXi bx B + boxA bx B) ×ˢ
      Icc (boxTh bt B) (boxTh bt B + boxB bt B) := by
  simp only [cellRect, boxXi, boxA, boxTh, boxB, add_sub_cancel]

/-- One cell of the assembly, in `(ξ, θ)` coordinates: kind 0 (`kind = false`) or kind ≥ 1. -/
lemma cell_bound (bx bt : ℕ → ℝ) {nx nt : ℕ} (hbx : ∀ i < nx, bx i < bx (i + 1))
    (hbt : ∀ j < nt, bt j < bt (j + 1)) (hbt0 : bt 0 = 0) (hbtn : bt nt = π) (B : CellBox)
    (hB : B.i0 < B.i1 ∧ B.i1 ≤ nx ∧ B.j0 < B.j1 ∧ B.j1 ≤ nt)
    {N : Point → Matrix Idx Idx ℝ} (hNm : ∀ i j, Measurable fun x => N x i j)
    (hNs : ∀ x i j, N x i j = N x j i) {C : ℝ} (hNb : ∀ x i j, |N x i j| ≤ C)
    {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w) {lim Γ : ℝ} (hlim : 0 ≤ lim)
    (hΓ : 0 ≤ Γ) (kind : Bool) (Z : CellCert)
    (h0 : kind = false → ∀ q ∈ cellRect bx bt B, ∀ z : Idx → ℝ, rqf (Ntil N q) z ≤ 0)
    (h1 : kind = true → Z.Valid N (boxXi bx B) (boxA bx B) (boxTh bt B) (boxB bt B) lim Γ) :
    ∫ q in cellRect bx bt B, exp (2 * q.1) * qf (N (lp q)) (w (lp q)) ≤
      (if kind = true then
        obsSq Z.Y (momC (boxXi bx B) (boxA bx B) (boxTh bt B) (boxB bt B) Z.m₁ Z.m₂ w) else 0) +
      Γ * (∫ q in cellRect bx bt B, exp (2 * q.1) * nsq (w (lp q))) +
      lim * ∫ q in cellRect bx bt B, exp (2 * q.1) * gradSq w (lp q) := by
  obtain ⟨hi01, hi1, hj01, hj1⟩ := hB
  have hθ₀ : -π < boxTh bt B := by
    have : 0 ≤ boxTh bt B := hbt0 ▸ mono_of_succ bt hbt (Nat.zero_le _) (by omega)
    linarith [pi_pos]
  have hθ₁ : boxTh bt B + boxB bt B ≤ π := by
    simp only [boxTh, boxB, add_sub_cancel]
    exact hbtn ▸ mono_of_succ bt hbt hj1 le_rfl
  rw [cellRect_eq] at h0 ⊢
  set Q := Icc (boxXi bx B) (boxXi bx B + boxA bx B) ×ˢ Icc (boxTh bt B) (boxTh bt B + boxB bt B)
    with hQ
  have hQm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQs : Q ⊆ strip := fun q hq => ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have conv : ∀ g : Point → ℝ, ∫ x in lp '' Q, g x = ∫ q in Q, exp (2 * q.1) * g (lp q) :=
    fun g => by rw [integral_image_lp hQm hQs]; simp only [smul_eq_mul]
  have e1 := conv fun x => qf (N x) (w x)
  have e2 := conv fun x => nsq (w x)
  have e3 := conv (gradSq w)
  rw [← e1, ← e2, ← e3]
  have hIn : 0 ≤ ∫ x in lp '' Q, nsq (w x) :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hIg : 0 ≤ ∫ x in lp '' Q, gradSq w x :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  cases kind with
  | false =>
    have := cell_step0 hθ₀ hθ₁ w (h0 rfl)
    simp only [Bool.false_eq_true, if_false, zero_add]
    linarith [mul_nonneg hΓ hIn, mul_nonneg hlim hIg]
  | true =>
    have V := h1 rfl
    have ha : 0 < boxA bx B := by
      have := (hbx B.i0 (by omega)).trans_le (mono_of_succ bx hbx (by omega : B.i0 + 1 ≤ B.i1) hi1)
      simp only [boxA]; linarith
    have hb : 0 < boxB bt B := by
      have := (hbt B.j0 (by omega)).trans_le (mono_of_succ bt hbt (by omega : B.j0 + 1 ≤ B.j1) hj1)
      simp only [boxB]; linarith
    have hs := cell_step V.hm₁ V.hm₂ V.pp₁ V.pp₂ V.hM₁ V.hM₂ ha hb hθ₀ hθ₁ hw hNm hNs
      (fun x _ i j => hNb x i j) V.hBs V.hτ V.huτ V.hu Z.Y V.hcst V.prem
    have g1 := mul_le_mul_of_nonneg_right V.gam hIn
    have g2 := mul_le_mul_of_nonneg_right V.budget hIg
    simp only [if_true]
    linarith

/-- **Assembly.** Over the upper half `lp((0, ∞) × [0, π])` of the exterior domain: the cells of a grid
with `bx 0 = 0`, `bt 0 = 0`, `bt nt = π` cover each element once; a kind-0 cell has `Ñ ≤ 0` on it, a
kind-≥1 cell carries a valid certificate with budget `lim` and `cst e^{-2ξ₀} ≤ Γ`; beyond the last knot
`N ≤ 0`. Then for `w` Lipschitz with compact support,
`∫ ⟨w, N w⟩ ≤ Σ_{kind ≥ 1} ‖Yᵀ m(w)‖² + lim ∫ |∇w|² + Γ ∫ |w|²`. -/
theorem cell_sum {nx nt nc : ℕ} (bx bt : ℕ → ℝ) (hbx : ∀ i < nx, bx i < bx (i + 1))
    (hbt : ∀ j < nt, bt j < bt (j + 1)) (hbx0 : bx 0 = 0) (hbt0 : bt 0 = 0) (hbtn : bt nt = π)
    (box : Fin nc → CellBox)
    (hbox : ∀ c, (box c).i0 < (box c).i1 ∧ (box c).i1 ≤ nx ∧ (box c).j0 < (box c).j1 ∧
      (box c).j1 ≤ nt)
    (hcover : ∀ i < nx, ∀ j < nt, (Finset.univ.filter fun c => (box c).Mem i j).card = 1)
    {N : Point → Matrix Idx Idx ℝ} (hNm : ∀ i j, Measurable fun x => N x i j)
    (hNs : ∀ x i j, N x i j = N x j i) {C : ℝ} (hNb : ∀ x i j, |N x i j| ≤ C)
    (hfar : ∀ q ∈ Ici (bx nx) ×ˢ Icc 0 π, ∀ z : Idx → ℝ, rqf (N (lp q)) z ≤ 0)
    (kind : Fin nc → Bool) (cert : Fin nc → CellCert) {lim Γ : ℝ} (hlim : 0 ≤ lim) (hΓ : 0 ≤ Γ)
    (h0 : ∀ c, kind c = false → ∀ q ∈ cellRect bx bt (box c), ∀ z : Idx → ℝ, rqf (Ntil N q) z ≤ 0)
    (h1 : ∀ c, kind c = true → (cert c).Valid N (boxXi bx (box c)) (boxA bx (box c))
      (boxTh bt (box c)) (boxB bt (box c)) lim Γ)
    {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w) (hws : HasCompactSupport w) :
    ∫ x in lp '' (Ioi 0 ×ˢ Icc 0 π), qf (N x) (w x) ≤
      (∑ c ∈ Finset.univ.filter (fun c => kind c = true),
        obsSq (cert c).Y (momC (boxXi bx (box c)) (boxA bx (box c)) (boxTh bt (box c))
          (boxB bt (box c)) (cert c).m₁ (cert c).m₂ w)) +
      lim * (∫ x in lp '' (Ioi 0 ×ˢ Icc 0 π), gradSq w x) +
      Γ * ∫ x in lp '' (Ioi 0 ×ˢ Icc 0 π), nsq (w x) := by
  set X := bx nx with hXdef
  have hX0 : 0 ≤ X := hbx0 ▸ mono_of_succ bx hbx (Nat.zero_le nx) le_rfl
  have hF := intlp_qf hNm hNb hw hws
  have hn := intlp_nsq hw hws
  have hg := intlp_grad hw hws
  have hSm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Icc 0 π) := measurableSet_Ioi.prod measurableSet_Icc
  have hSs : Ioi (0 : ℝ) ×ˢ Icc 0 π ⊆ strip := fun q hq =>
    ⟨mem_univ _, by linarith [hq.2.1, pi_pos], hq.2.2⟩
  have hSSb : Ioi (0 : ℝ) ×ˢ Icc 0 π ⊆ Ici 0 ×ˢ Icc 0 π := prod_mono Ioi_subset_Ici_self subset_rfl
  have conv : ∀ g : Point → ℝ, ∫ x in lp '' (Ioi 0 ×ˢ Icc 0 π), g x =
      ∫ q in Ioi 0 ×ˢ Icc 0 π, exp (2 * q.1) * g (lp q) :=
    fun g => by rw [integral_image_lp hSm hSs]; simp only [smul_eq_mul]
  have e1 := conv fun x => qf (N x) (w x)
  have e2 := conv fun x => nsq (w x)
  have e3 := conv (gradSq w)
  rw [e1, e2, e3]
  -- the grid rectangle and its half-open version
  have hReq : Icc (bx 0) (bx nx) ×ˢ Icc (bt 0) (bt nt) = Icc 0 X ×ˢ Icc 0 π := by
    rw [hbx0, hbt0, hbtn]
  have hRSb : Icc 0 X ×ˢ Icc 0 π ⊆ Ici 0 ×ˢ Icc 0 π := prod_mono Icc_subset_Ici_self subset_rfl
  have hae : (Ioc 0 X ×ˢ Icc 0 π : Set (ℝ × ℝ)) =ᵐ[volume] Icc 0 X ×ˢ Icc 0 π := by
    rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Filter.EventuallyEq.rfl
  have hcov : ∀ f : ℝ × ℝ → ℝ, IntegrableOn f (Ici 0 ×ˢ Icc 0 π) →
      ∫ q in Ioc 0 X ×ˢ Icc 0 π, f q = ∑ c, ∫ q in cellRect bx bt (box c), f q := by
    intro f hf
    rw [setIntegral_congr_set hae, ← hReq]
    exact grid_cover bx bt hbx hbt box hbox hcover (hf.mono_set (hReq ▸ hRSb))
  have hR'S : Ioc 0 X ×ˢ Icc 0 π ⊆ Ioi (0 : ℝ) ×ˢ Icc 0 π := prod_mono Ioc_subset_Ioi_self subset_rfl
  have hmono : ∀ g : ℝ × ℝ → ℝ, IntegrableOn g (Ici 0 ×ˢ Icc 0 π) → (∀ q, 0 ≤ g q) →
      ∑ c, ∫ q in cellRect bx bt (box c), g q ≤ ∫ q in Ioi 0 ×ˢ Icc 0 π, g q := by
    intro g hgi hg0
    rw [← hcov g hgi]
    exact setIntegral_mono_set (hgi.mono_set hSSb) (Filter.Eventually.of_forall hg0)
      hR'S.eventuallyLE
  -- split off the far region
  have hsplit : Ioi (0 : ℝ) ×ˢ Icc 0 π = (Ioc 0 X ×ˢ Icc 0 π) ∪ (Ioi X ×ˢ Icc 0 π) := by
    rw [← union_prod, Ioc_union_Ioi_eq_Ioi hX0]
  have hdisj : Disjoint (Ioc 0 X ×ˢ Icc 0 π) (Ioi X ×ˢ Icc (0 : ℝ) π) := by
    rw [Set.disjoint_left]
    rintro q ⟨⟨-, h1⟩, -⟩ ⟨h2, -⟩
    exact absurd (lt_of_lt_of_le (mem_Ioi.1 h2) h1) (lt_irrefl _)
  have hFar : ∫ q in Ioi X ×ˢ Icc 0 π, exp (2 * q.1) * qf (N (lp q)) (w (lp q)) ≤ 0 := by
    refine setIntegral_nonpos (measurableSet_Ioi.prod measurableSet_Icc) fun q hq => ?_
    have h := qf_le_of_real (A := N (lp q)) (u := 0)
      (fun z => by rw [zero_mul]; exact hfar q ⟨mem_Ici.2 (le_of_lt (mem_Ioi.1 hq.1)), hq.2⟩ z) (w (lp q))
    rw [zero_mul] at h
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h
  have hFS : IntegrableOn (fun q : ℝ × ℝ => exp (2 * q.1) * qf (N (lp q)) (w (lp q)))
      (Ioi 0 ×ˢ Icc 0 π) := hF.mono_set hSSb
  rw [hsplit] at hFS
  have hLS : ∫ q in Ioi 0 ×ˢ Icc 0 π, exp (2 * q.1) * qf (N (lp q)) (w (lp q)) =
      (∫ q in Ioc 0 X ×ˢ Icc 0 π, exp (2 * q.1) * qf (N (lp q)) (w (lp q))) +
        ∫ q in Ioi X ×ˢ Icc 0 π, exp (2 * q.1) * qf (N (lp q)) (w (lp q)) := by
    rw [hsplit, setIntegral_union hdisj (measurableSet_Ioi.prod measurableSet_Icc)
      (hFS.mono_set subset_union_left) (hFS.mono_set subset_union_right)]
  rw [hLS, hcov _ hF]
  -- the cells
  have hcell := fun c => cell_bound bx bt hbx hbt hbt0 hbtn (box c) (hbox c) hNm hNs hNb hw hlim hΓ
    (kind c) (cert c) (h0 c) (h1 c)
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hcell c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter] at hsum
  have hN := hmono _ hn fun q => mul_nonneg (exp_pos _).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hG := hmono _ hg fun q => mul_nonneg (exp_pos _).le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have g1 := mul_le_mul_of_nonneg_left hN hΓ
  have g2 := mul_le_mul_of_nonneg_left hG hlim
  linarith

end Karman.Wake.LogPolar

#print axioms Karman.Wake.LogPolar.legN_orth
#print axioms Karman.Wake.LogPolar.cellL_orth
#print axioms Karman.Wake.LogPolar.tensor_span
#print axioms Karman.Wake.LogPolar.cell_span
#print axioms Karman.Wake.LogPolar.cell_step
#print axioms Karman.Wake.LogPolar.cell_step0
#print axioms Karman.Wake.LogPolar.grid_cover
#print axioms Karman.Wake.LogPolar.grid_cover_lp
#print axioms Karman.Wake.LogPolar.cell_sum
