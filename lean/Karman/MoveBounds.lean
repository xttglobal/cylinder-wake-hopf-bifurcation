import Karman.TransportMap
import Karman.CurlIdentity
import Karman.CellProduct

/-!
# Pointwise constant of the moving pairing

For a trace-free gradient `G` (div-free test field), real `b` and complex `x`, the pairing of `G` with
`bvec b x = b⊗x + x⊗b` only sees the symmetric part of `G` and the trace-free part of `bvec`, whose squared
norm is `2|b|²|x|²`. Design: `notes/lean/move-pair-spec.md`.
-/

namespace Karman.Wake.Move

open Complex

/-- Symmetric part of a 2×2 matrix. -/
noncomputable def symM (G : Fin 2 × Fin 2 → ℂ) (p : Fin 2 × Fin 2) : ℂ := (G p + G (p.2, p.1)) / 2

/-- Trace-free part of `b⊗x + x⊗b`. -/
def tfM (b : Fin 2 → ℝ) (x : Fin 2 → ℂ) (p : Fin 2 × Fin 2) : ℂ :=
  ((b p.1 : ℂ) * x p.2 + x p.1 * (b p.2 : ℂ))
    - (if p.1 = p.2 then ((b 0 : ℂ) * x 0 + (b 1 : ℂ) * x 1) else 0)

theorem pair_eq (G : Fin 2 × Fin 2 → ℂ) (hG : G (0, 0) + G (1, 1) = 0)
    (b : Fin 2 → ℝ) (x : Fin 2 → ℂ) :
    (∑ p : Fin 2 × Fin 2, (starRingEnd ℂ) (G p) * ((b p.1 : ℂ) * x p.2 + x p.1 * (b p.2 : ℂ)))
      = ∑ p : Fin 2 × Fin 2, (starRingEnd ℂ) (symM G p) * tfM b x p := by
  have h11 : G (1, 1) = -G (0, 0) := by linear_combination hG
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, symM, tfM, h11, map_add, map_neg, map_div₀,
    map_ofNat]
  simp
  ring

theorem tfM_sq (b : Fin 2 → ℝ) (x : Fin 2 → ℂ) :
    ∑ p : Fin 2 × Fin 2, ‖tfM b x p‖ ^ 2 = 2 * (b 0 ^ 2 + b 1 ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
  simp only [← normSq_eq_norm_sq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, tfM]
  simp only [normSq_apply, Fin.isValue, if_true, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff]
  simp
  ring

/-- Pointwise pairing bound: for `G` with `G 0 0 + G 1 1 = 0`,
`|Σ conj(G p)·(b⊗x + x⊗b) p| ≤ √2 |sym G| |b| |x|`, in squared form. -/
theorem pair_sq_le (G : Fin 2 × Fin 2 → ℂ) (hG : G (0, 0) + G (1, 1) = 0)
    (b : Fin 2 → ℝ) (x : Fin 2 → ℂ) :
    ‖∑ p : Fin 2 × Fin 2, (starRingEnd ℂ) (G p) * ((b p.1 : ℂ) * x p.2 + x p.1 * (b p.2 : ℂ))‖ ^ 2
      ≤ 2 * (∑ p : Fin 2 × Fin 2, ‖symM G p‖ ^ 2)
          * ((b 0 ^ 2 + b 1 ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)) := by
  rw [pair_eq G hG]
  let a : EuclideanSpace ℂ (Fin 2 × Fin 2) := WithLp.toLp 2 (symM G)
  let c : EuclideanSpace ℂ (Fin 2 × Fin 2) := WithLp.toLp 2 (tfM b x)
  have hi : inner ℂ a c = ∑ p : Fin 2 × Fin 2, (starRingEnd ℂ) (symM G p) * tfM b x p := by
    simp only [a, c, PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [mul_comm]
  have ha : ‖a‖ ^ 2 = ∑ p : Fin 2 × Fin 2, ‖symM G p‖ ^ 2 := by
    simp [a, EuclideanSpace.norm_sq_eq]
  have hc : ‖c‖ ^ 2 = 2 * (b 0 ^ 2 + b 1 ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
    rw [← tfM_sq]; simp [c, EuclideanSpace.norm_sq_eq]
  rw [← hi]
  have h := norm_inner_le_norm (𝕜 := ℂ) a c
  have h2 : ‖inner ℂ a c‖ ^ 2 ≤ (‖a‖ * ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, ha, hc] at h2
  linarith


/-! ## The symmetric gradient carries half the energy -/

namespace Sym
open MeasureTheory
open scoped ComplexConjugate
open Karman.Wake.VK

/-- Symmetric gradient component at a point. -/
noncomputable def symD (u : Field ℂ) (x : Point) (i k : Idx) : ℂ :=
  (partialD i u x k + partialD k u x i) / 2

lemma pt_sym (u v : Field ℂ) (x : Point) :
    ∑ i : Idx, ∑ k : Idx, conj (symD v x i k) * symD u x i k =
      (1/2 : ℂ) * (∑ i : Idx, ∑ k : Idx, conj (partialD i v x k) * partialD i u x k)
      + (1/2 : ℂ) * (conj (divAt v x) * divAt u x)
      + (1/2 : ℂ) * ((conj (partialD 0 v x 1) * partialD 1 u x 0 - conj (partialD 1 v x 1) * partialD 0 u x 0)
          + (conj (partialD 1 v x 0) * partialD 0 u x 1 - conj (partialD 0 v x 0) * partialD 1 u x 1)) := by
  simp only [symD, divAt, Fin.sum_univ_two, map_add, map_div₀, map_ofNat]
  ring

/-- Plane version: ∫ conj(sym∇v)·sym∇u = ½∫ conj(∇v)·∇u + ½∫ conj(div v) div u. -/
theorem sym_plane {u v : Field ℂ} (hu : LipSol u) (hv : LipSol v) :
    ∫ x, ∑ i : Idx, ∑ k : Idx, conj (symD v x i k) * symD u x i k =
      (1/2 : ℂ) * (∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i v x k) * partialD i u x k)
      + (1/2 : ℂ) * (∫ x, conj (divAt v x) * divAt u x) := by
  have I := fun i j k l => integrable_prod_partialD hu hv i j k l
  simp_rw [pt_sym u v]
  have hsum : Integrable (fun x => ∑ i : Idx, ∑ k : Idx, conj (partialD i v x k) * partialD i u x k) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => I i i k k
  have hdiv : Integrable (fun x => conj (divAt v x) * divAt u x) := by
    refine (((I 0 0 0 0).add (I 0 1 0 1)).add ((I 1 0 1 0).add (I 1 1 1 1))).congr
      (ae_of_all _ fun x => ?_)
    simp only [divAt, map_add, Pi.add_apply]; ring
  have hA : Integrable (fun x => conj (partialD 0 v x 1) * partialD 1 u x 0
      - conj (partialD 1 v x 1) * partialD 0 u x 0) := (I 0 1 1 0).sub (I 1 0 1 0)
  have hB : Integrable (fun x => conj (partialD 1 v x 0) * partialD 0 u x 1
      - conj (partialD 0 v x 0) * partialD 1 u x 1) := (I 1 0 0 1).sub (I 0 1 0 1)
  have hbr : ∫ x, ((conj (partialD 0 v x 1) * partialD 1 u x 0 - conj (partialD 1 v x 1) * partialD 0 u x 0)
      + (conj (partialD 1 v x 0) * partialD 0 u x 1 - conj (partialD 0 v x 0) * partialD 1 u x 1)) = 0 := by
    rw [integral_add hA hB, integral_sub (I 0 1 1 0) (I 1 0 1 0), integral_sub (I 1 0 0 1) (I 0 1 0 1),
      null_lagrangian_comp hu hv 1 0, null_lagrangian_comp hu hv 0 1]
    simp
  have h1 : Integrable (fun x => (1/2 : ℂ) * (∑ i : Idx, ∑ k : Idx, conj (partialD i v x k) * partialD i u x k)
      + (1/2 : ℂ) * (conj (divAt v x) * divAt u x)) := (hsum.const_mul _).add (hdiv.const_mul _)
  have h2 : Integrable (fun x => (1/2 : ℂ) * ((conj (partialD 0 v x 1) * partialD 1 u x 0
      - conj (partialD 1 v x 1) * partialD 0 u x 0)
      + (conj (partialD 1 v x 0) * partialD 0 u x 1 - conj (partialD 0 v x 0) * partialD 1 u x 1))) :=
    (hA.add hB).const_mul _
  rw [integral_add h1 h2, integral_add (hsum.const_mul _) (hdiv.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, hbr, mul_zero, add_zero]

/-- On Ω, for trial fields (a.e. div-free there): ∫_Ω conj(sym∇v)·sym∇u = ½∫_Ω conj(∇v)·∇u. -/
theorem sym_half {u v : Field ℂ} (hu : LipSol u) (hv : LipSol v) :
    ∫ x, ∑ i : Idx, ∑ k : Idx, conj (symD v x i k) * symD u x i k ∂dx =
      (1/2 : ℂ) * ∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i v x k) * partialD i u x k ∂dx := by
  have hdiv0 : ∫ x, conj (divAt v x) * divAt u x = 0 := by
    have hR := integral_dx_eq hu hv (fun x => conj (divAt v x) * divAt u x)
      (fun x h0 h1 => by simp [divAt, h0, h1])
    rw [← hR]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu.2.2.2] with x hx
    simp [divAt, hx]
  have hL := integral_dx_eq hu hv (fun x => ∑ i : Idx, ∑ k : Idx, conj (symD v x i k) * symD u x i k)
    (fun x h0 h1 => by simp [symD, h0, h1])
  have hR := integral_dx_eq hu hv (fun x => ∑ i : Idx, ∑ k : Idx, conj (partialD i v x k) * partialD i u x k)
    (fun x h0 h1 => by simp [h0, h1])
  rw [hL, hR, sym_plane hu hv, hdiv0, mul_zero, add_zero]

/-- Real form of `sym_half`: ∫_Ω Σ|sym∇y|² = ½ ∫_Ω Σ|∇y|². -/
theorem sym_half_re {y : Field ℂ} (hy : LipSol y) :
    ∫ x, ∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2 ∂dx =
      (1/2 : ℝ) * ∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i y x k‖ ^ 2 ∂dx := by
  have h := sym_half hy hy
  simp only [Complex.conj_mul'] at h
  have e1 : (∫ x, ∑ i : Idx, ∑ k : Idx, ((‖symD y x i k‖ ^ 2 : ℝ) : ℂ) ∂dx) =
      ((∫ x, ∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2 ∂dx : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  have e2 : (∫ x, ∑ i : Idx, ∑ k : Idx, ((‖partialD i y x k‖ ^ 2 : ℝ) : ℂ) ∂dx) =
      ((∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i y x k‖ ^ 2 ∂dx : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  push_cast at e1 e2
  rw [e1, e2] at h
  apply Complex.ofReal_injective
  rw [h]; push_cast; ring

/-- Pointwise: at a point where `y` is divergence-free,
‖Σ conj(∂y)·bvec b u‖ ≤ (√2 |sym∇y|)·(|b||u|). -/
lemma pair_pt (y u : Field ℂ) (b : Point → Idx → ℝ) (x : Point)
    (hdiv : partialD 0 y x 0 + partialD 1 y x 1 = 0) :
    ‖∑ p : Idx × Idx, conj (partialD p.1 y x p.2) * bvec b u x p‖ ≤
      (Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2)) *
        (Real.sqrt (b x 0 ^ 2 + b x 1 ^ 2) * Real.sqrt (‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2)) := by
  have h := pair_sq_le (fun p => partialD p.1 y x p.2) hdiv (b x) (u x)
  have hs : (∑ p : Idx × Idx, ‖symM (fun p => partialD p.1 y x p.2) p‖ ^ 2) =
      ∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2 := by
    rw [Fintype.sum_prod_type]; rfl
  rw [hs] at h
  simp only [bvec_apply]
  have hS0 : 0 ≤ ∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ b x 0 ^ 2 + b x 1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_mul hB0,
    ← Real.sqrt_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hS0)]
  exact Real.le_sqrt_of_sq_le h

lemma integrable_of_bounded_cpt_re {h : Point → ℝ} (hm : AEStronglyMeasurable h volume) {C : ℝ}
    (hb : ∀ x, ‖h x‖ ≤ C) {K : Set Point} (hK : IsCompact K) (h0 : ∀ x ∉ K, h x = 0) :
    Integrable h volume := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := K)
    (fun x hx => by by_contra hxK; exact hx (h0 x hxK))]
  exact IntegrableOn.of_bound hK.measure_lt_top hm.restrict C (ae_of_all _ hb)

/-- Σ|sym∇y|² is integrable over the plane for a trial field. -/
lemma integrable_symSq {y : Field ℂ} (hy : LipSol y) :
    Integrable (fun x => ∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2) volume := by
  obtain ⟨C, hC⟩ := hy.bound_partialD
  have hm : ∀ i k, Measurable (fun x => symD y x i k) := fun i k =>
    ((measurable_partialD y i k).add (measurable_partialD y k i)).div_const 2
  have hsd : ∀ x i k, ‖symD y x i k‖ ≤ C := fun x i k => by
    unfold symD
    rw [norm_div, Complex.norm_ofNat]
    have := norm_add_le (partialD i y x k) (partialD k y x i)
    linarith [hC i k x, hC k i x]
  refine integrable_of_bounded_cpt_re (C := 4 * C ^ 2)
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      ((hm i k).norm.pow_const 2)).aestronglyMeasurable (fun x => ?_) hy.2.1 (fun x hx => ?_)
  · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Fin.sum_univ_two]
    have h0 := fun i k => pow_le_pow_left₀ (norm_nonneg _) (hsd x i k) 2
    linarith [h0 0 0, h0 0 1, h0 1 0, h0 1 1]
  · simp [symD, (vanish hx).2]

/-- **Integrated pairing bound.** For trial fields `y`, `u`, a bounded measurable real field `b` and any
region `S`: |∫_S ⟨∇y, b⊗u + u⊗b⟩| ≤ ‖∇y‖_{2,Ω} · ‖|b||u|‖_{2,S}. -/
theorem pair_int_le {y u : Field ℂ} (hy : LipSol y) (hu : LipSol u) {b : Point → Idx → ℝ}
    (hbm : ∀ k, Measurable fun x => b x k) {Bb : ℝ} (hB : ∀ x k, |b x k| ≤ Bb) (S : Set Point) :
    ‖∫ x in S, ∑ p : Idx × Idx, conj (partialD p.1 y x p.2) * bvec b u x p ∂dx‖ ≤
      Real.sqrt (∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i y x k‖ ^ 2 ∂dx) *
        Real.sqrt (∫ x in S, (b x 0 ^ 2 + b x 1 ^ 2) * (‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2) ∂dx) := by
  set μ := dx.restrict S
  set F := fun x => ∑ p : Idx × Idx, conj (partialD p.1 y x p.2) * bvec b u x p
  set Ss := fun x => ∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2
  set BU := fun x => (b x 0 ^ 2 + b x 1 ^ 2) * (‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2)
  have hSs0 : ∀ x, 0 ≤ Ss x := fun x =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBU0 : ∀ x, 0 ≤ BU x := fun x =>
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  let p := fun x => Real.sqrt 2 * Real.sqrt (Ss x)
  let q := fun x => Real.sqrt (b x 0 ^ 2 + b x 1 ^ 2) * Real.sqrt (‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2)
  have hp2 : ∀ x, p x ^ 2 = 2 * Ss x := fun x => by
    simp only [p, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (hSs0 x)]
  have hq2 : ∀ x, q x ^ 2 = BU x := fun x => by
    simp only [q, BU, mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hSsI : Integrable Ss volume := integrable_symSq hy
  -- integrability of BU
  have hBUI : Integrable BU volume := by
    obtain ⟨C, hC⟩ := hu.bound
    have hBb : ∀ x, b x 0 ^ 2 + b x 1 ^ 2 ≤ 2 * Bb ^ 2 := fun x => by
      have h0 := sq_le_sq' (abs_le.1 (hB x 0)).1 (abs_le.1 (hB x 0)).2
      have h1 := sq_le_sq' (abs_le.1 (hB x 1)).1 (abs_le.1 (hB x 1)).2
      linarith
    have hUb : ∀ x, ‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2 ≤ 2 * C ^ 2 := fun x => by
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (hC 0 x) 2
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC 1 x) 2
      linarith
    refine integrable_of_bounded_cpt_re (C := 2 * Bb ^ 2 * (2 * C ^ 2)) ?_ (fun x => ?_) hu.2.1
      (fun x hx => ?_)
    · have hum : ∀ k, Measurable fun x => u x k := fun k =>
        ((continuous_apply k).comp hu.continuous).measurable
      exact ((((hbm 0).pow_const 2).add ((hbm 1).pow_const 2)).mul
        (((hum 0).norm.pow_const 2).add ((hum 1).norm.pow_const 2))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hBU0 x)]
      exact mul_le_mul (hBb x) (hUb x) (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (by nlinarith [sq_nonneg Bb])
    · simp [BU, (vanish hx).1]
  have hpm : AEStronglyMeasurable p μ := by
    have : Measurable Ss := by
      have hm : ∀ i k, Measurable (fun x => symD y x i k) := fun i k =>
        ((measurable_partialD y i k).add (measurable_partialD y k i)).div_const 2
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
        ((hm i k).norm.pow_const 2)
    exact (this.sqrt.const_mul _).aestronglyMeasurable
  have hqm : AEStronglyMeasurable q μ := by
    have hum : ∀ k, Measurable fun x => u x k := fun k =>
      ((continuous_apply k).comp hu.continuous).measurable
    exact ((((hbm 0).pow_const 2).add ((hbm 1).pow_const 2)).sqrt.mul
      (((hum 0).norm.pow_const 2).add ((hum 1).norm.pow_const 2)).sqrt).aestronglyMeasurable
  have hdxI : ∀ {f : Point → ℝ}, Integrable f volume → Integrable f μ := fun h =>
    (h.restrict (s := Ω)).restrict
  have hp : MemLp p 2 μ := (memLp_two_iff_integrable_sq hpm).2
    ((hdxI (hSsI.const_mul 2)).congr (ae_of_all _ fun x => (hp2 x).symm))
  have hq : MemLp q 2 μ := (memLp_two_iff_integrable_sq hqm).2
    ((hdxI hBUI).congr (ae_of_all _ fun x => (hq2 x).symm))
  have hGy : 0 ≤ ∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i y x k‖ ^ 2 ∂dx :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp' : ∫ x, p x ^ 2 ∂μ ≤ Real.sqrt (∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i y x k‖ ^ 2 ∂dx) ^ 2 := by
    rw [Real.sq_sqrt hGy]
    simp_rw [hp2]
    calc ∫ x, 2 * Ss x ∂μ ≤ ∫ x, 2 * Ss x ∂dx :=
          setIntegral_le_integral ((hSsI.const_mul 2).restrict)
            (ae_of_all _ fun x => mul_nonneg (by norm_num) (hSs0 x))
      _ = _ := by rw [integral_const_mul, sym_half_re hy]; ring
  have hh : ∀ᵐ x ∂μ, |‖F x‖| ≤ ‖p x‖ * ‖q x‖ := by
    filter_upwards [ae_restrict_of_ae (s := S) hy.2.2.2] with x hx
    rw [abs_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact pair_pt y u b x hx
  have hc := cell_product μ (fun x => ‖F x‖) p q _ (Real.sqrt_nonneg _) hp hq hp' hh
  simp_rw [hq2] at hc
  calc ‖∫ x, F x ∂μ‖ ≤ ∫ x, ‖F x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ |∫ x, ‖F x‖ ∂μ| := le_abs_self _
    _ ≤ _ := hc

section Op
variable (κ : ℝ) [hκ : Fact (0 < κ)]

/-- ‖∇v‖²_{2,Ω} ≤ ‖v‖²_{V_κ} on trial fields. -/
lemma grad_sq_le (v : TestSol κ) :
    ∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i v.val x k‖ ^ 2 ∂dx ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_eq]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (((integrable_jet κ v.lip v.lip).re).congr (ae_of_all _ fun x => jet_self_re κ _ x))
    (ae_of_all _ fun x => ?_)
  have : 0 ≤ κ * ∑ k : Idx, ‖v.val x k‖ ^ 2 :=
    mul_nonneg hκ.out.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only
  linarith

/-- **Transport pairing on trial fields, constant 1.**
|⟨z, 𝒯(b) v⟩| ≤ ‖z‖_{V_κ} · ‖|b||v|‖_{2,Ω}. -/
theorem transOp_test_le (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    (v z : TestSol κ) :
    ‖inner ℂ (toVκ κ z) (transOp κ b hb B hB (toVκ κ v))‖ ≤
      ‖z‖ * Real.sqrt (∫ x, (b x 0 ^ 2 + b x 1 ^ 2) * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ∂dx) := by
  rw [inner_transOp_toVκ, norm_neg]
  have h := pair_int_le z.lip v.lip (fun k => (measurable_pi_apply k).comp hb) hB Set.univ
  simp only [Measure.restrict_univ] at h
  simp only [Fintype.sum_prod_type, bvec_apply] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg z)]
  exact Real.sqrt_le_sqrt (grad_sq_le κ z)

/-- **Transport pairing on V_κ against the mass norm.** If |b| ≤ M pointwise (Euclidean), then
|⟨z, 𝒯(b)v⟩| ≤ M ‖z‖_{V_κ} ‖ι v‖_{L²}. -/
theorem transOp_le_mass (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, b x 0 ^ 2 + b x 1 ^ 2 ≤ M ^ 2) (v z : Vκ κ) :
    ‖inner ℂ z (transOp κ b hb B hB v)‖ ≤ M * ‖z‖ * ‖ι κ v‖ := by
  have hcl : IsClosed {p : UniformSpace.Completion (TestSol κ) × UniformSpace.Completion (TestSol κ) |
      ‖inner ℂ (p.2 : Vκ κ) (transOp κ b hb B hB p.1)‖ ≤ M * ‖(p.2 : Vκ κ)‖ * ‖ι κ p.1‖} := by
    refine isClosed_le ?_ ?_
    · exact (continuous_snd.inner ((transOp κ b hb B hB).continuous.comp continuous_fst)).norm
    · exact (continuous_const.mul continuous_snd.norm).mul ((ι κ).continuous.comp continuous_fst).norm
  refine UniformSpace.Completion.induction_on₂ (p := fun v z : UniformSpace.Completion (TestSol κ) =>
    ‖inner ℂ (z : Vκ κ) (transOp κ b hb B hB v)‖ ≤ M * ‖(z : Vκ κ)‖ * ‖ι κ v‖) v z hcl fun u w => ?_
  change ‖inner ℂ (toVκ κ w) (transOp κ b hb B hB (toVκ κ u))‖ ≤ M * ‖toVκ κ w‖ * ‖ι κ (toVκ κ u)‖
  rw [norm_toVκ, ι_toVκ, ι₀_apply]
  refine (transOp_test_le κ b hb B hB u w).trans ?_
  rw [mul_assoc, mul_comm M, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.sqrt_sq hM0, ← Real.sqrt_sq (norm_nonneg (ι₀ₗ κ u)), ← Real.sqrt_mul (sq_nonneg _),
    norm_ι₀ₗ_sq, mul_comm _ (M ^ 2), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_ (ae_of_all _ fun x => ?_))
  · obtain ⟨C, hC⟩ := u.lip.bound
    have hum : ∀ k, Measurable fun x => u.val x k := fun k =>
      ((continuous_apply k).comp u.lip.continuous).measurable
    have hI : Integrable (fun x => M ^ 2 * ∑ k : Idx, ‖u.val x k‖ ^ 2) volume := by
      refine integrable_of_bounded_cpt_re (C := M ^ 2 * (2 * C ^ 2))
        ((Finset.measurable_sum _ fun k _ => (hum k).norm.pow_const 2).const_mul _).aestronglyMeasurable
        (fun x => ?_) u.lip.2.1 (fun x hx => by simp [(vanish hx).1])
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)), Fin.sum_univ_two]
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (hC 0 x) 2
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC 1 x) 2
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M)
    exact hI.restrict
  · simp only [Fin.sum_univ_two]
    exact mul_le_mul_of_nonneg_right (hM x) (add_nonneg (sq_nonneg _) (sq_nonneg _))

end Op

end Sym

#print axioms pair_sq_le
#print axioms Sym.sym_half
#print axioms Sym.pair_int_le
#print axioms Sym.transOp_test_le
#print axioms Sym.transOp_le_mass

end Karman.Wake.Move
