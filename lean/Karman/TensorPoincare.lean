import Karman.TensorPoincare5

/-! # Tensor Poincaré on a rectangle from the one-dimensional inequality

`tensor_poincare`: for `v` Lipschitz on `R = [x₀, x₀+a] × [y₀, y₀+b]` and constants `M₁`, `M₂` for which the
one-dimensional projection Poincaré inequality holds (`ProjPoincare m₁ M₁`, `ProjPoincare m₂ M₂`, taken as
hypotheses), the L²(R) projection `P` of `v` onto tensor polynomials of bidegree `≤ (m₁, m₂)` satisfies

  ∫_R ‖v - P‖² ≤ (a²/M₁) ∫_R ‖∂₁v‖² + (b²/M₂) ∫_R ‖∂₂v‖²,

`∂₁v = fderiv ℝ v z (1, 0)`, `∂₂v = fderiv ℝ v z (0, 1)` (the repository's `partialD`).
Parts: `TensorPoincare1` (orthonormal polynomials), `2` (one-dimensional projection), `3` (Fubini, fibre
derivatives, `IsTensorPoly`), `4` (tensor projection identities), `5` (the inequality for globally Lipschitz
`v`); here the orthogonality of `v - P` and the reduction to a globally Lipschitz field (`v ∘ clamp`).
Spec: `../notes/lean/tensor-poincare-spec.md`.
-/

noncomputable section
namespace Karman.Wake.Poinc
open Polynomial MeasureTheory Set
open scoped ComplexConjugate

section ortho
variable {x₀ a y₀ b : ℝ} {φ ψ : ℕ → ℝ[X]} {v : ℝ × ℝ → ℂ}

/-- A monomial of degree `< n` is the Fourier sum of the orthonormal family. -/
lemma pow_eq_sum_pf {n : ℕ} (h : IsONB x₀ a n φ) {k : ℕ} (hk : k < n) (x : ℝ) :
    (x : ℂ) ^ k = ∑ i ∈ Finset.range n, (pip x₀ a (φ i) (X ^ k) : ℂ) * pf (φ i) x := by
  have := congrArg (fun p : ℝ[X] => ((p.eval x : ℝ) : ℂ)) (h.span k hk)
  simp only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at this
  push_cast at this; simpa [pf] using this

/-- `F` is integrable on `S` with integral zero. -/
def ZI (S : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℂ) : Prop := IntegrableOn F S ∧ ∫ z in S, F z = 0

lemma ZI.sum {S : Set (ℝ × ℝ)} {ι : Type*} (s : Finset ι) (F : ι → ℝ × ℝ → ℂ)
    (h : ∀ i ∈ s, ZI S (F i)) : ZI S (fun z => ∑ i ∈ s, F i z) :=
  ⟨integrable_finsetSum s fun i hi => (h i hi).1, by
    rw [integral_finsetSum s fun i hi => (h i hi).1]
    exact Finset.sum_eq_zero fun i hi => (h i hi).2⟩

lemma ZI.const_mul {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℂ} (c : ℂ) (h : ZI S F) :
    ZI S (fun z => c * F z) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2, mul_zero]⟩

lemma ZI.congr {S : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℂ} (h : ZI S F) (e : ∀ z, F z = G z) : ZI S G := by
  have : F = G := funext e
  rwa [← this]

/-- `v - tP` is orthogonal to `φᵢ(x) ψⱼ(y)`. -/
lemma int_phipsi_zero {n₁ n₂ : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : IsONB x₀ a n₁ φ)
    (hψ : IsONB y₀ b n₂ ψ) (hv : Continuous v) {i j : ℕ} (hi : i < n₁) (hj : j < n₂) :
    ∫ z in rect x₀ a y₀ b, pf (φ i) z.1 * pf (ψ j) z.2 * (v z - tP x₀ a y₀ b n₁ n₂ φ ψ v z) = 0 := by
  have hTc : Continuous (tP x₀ a y₀ b n₁ n₂ φ ψ v) := continuous_tP
  have hc : Continuous fun z : ℝ × ℝ =>
      pf (φ i) z.1 * pf (ψ j) z.2 * (v z - tP x₀ a y₀ b n₁ n₂ φ ψ v z) :=
    (((continuous_pf _).comp continuous_fst).mul ((continuous_pf _).comp continuous_snd)).mul
      (hv.sub hTc)
  rw [fubini_yx ha hb (intOn_rect hc)]
  have inner : ∀ y, ∫ x in x₀..x₀ + a,
      pf (φ i) x * pf (ψ j) y * (v (x, y) - tP x₀ a y₀ b n₁ n₂ φ ψ v (x, y))
      = pf (ψ j) y * gg x₀ a y₀ b n₂ φ ψ v i y := by
    intro y
    have hu : Continuous fun x => v (x, y) := hv.comp (continuous_id.prodMk continuous_const)
    have hcip : cip x₀ a (pf (φ i)) (fun x => v (x, y) - tP x₀ a y₀ b n₁ n₂ φ ψ v (x, y))
        = gg x₀ a y₀ b n₂ φ ψ v i y := by
      simp_rw [decomp (x₀ := x₀) (a := a) (y₀ := y₀) (b := b) (n₁ := n₁) (n₂ := n₂) (φ := φ)
        (ψ := ψ) (v := v) _ y]
      rw [cip_add_right (continuous_pf _)
        (show Continuous fun x => v (x, y) - proj x₀ a n₁ φ (fun x => v (x, y)) x from
          hu.sub (continuous_proj _)) (continuous_sum_pf _ _ _),
        cip_pf_sub_proj hφ hu hi, cip_pf_sum hφ hi, zero_add]
    rw [← hcip]
    unfold cip
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x; rw [conj_pf]; ring
  simp_rw [inner]
  have hg : cip y₀ b (pf (ψ j)) (gg x₀ a y₀ b n₂ φ ψ v i) = 0 := by
    unfold gg
    rw [cip_sub_right (continuous_pf _) (continuous_cx hv i) (continuous_sum_pf _ _ _),
      cip_pf_sum hψ hj]
    unfold cc coef; ring
  rw [← hg]
  unfold cip
  congr 1; ext y; rw [conj_pf]

/-- `v - tP` is orthogonal to every tensor polynomial. -/
lemma ortho_tP {m₁ m₂ : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : IsONB x₀ a (m₁ + 1) φ)
    (hψ : IsONB y₀ b (m₂ + 1) ψ) (hv : Continuous v) (Q : ℝ × ℝ → ℂ) (hQ : IsTensorPoly m₁ m₂ Q) :
    ∫ z in rect x₀ a y₀ b, conj (Q z) * (v z - tP x₀ a y₀ b (m₁ + 1) (m₂ + 1) φ ψ v z) = 0 := by
  obtain ⟨d, hd⟩ := hQ
  have hTc : Continuous (tP x₀ a y₀ b (m₁ + 1) (m₂ + 1) φ ψ v) := continuous_tP
  have base : ∀ i < m₁ + 1, ∀ j < m₂ + 1, ZI (rect x₀ a y₀ b) (fun z =>
      pf (φ i) z.1 * pf (ψ j) z.2 * (v z - tP x₀ a y₀ b (m₁ + 1) (m₂ + 1) φ ψ v z)) :=
    fun i hi j hj => ⟨intOn_rect ((((continuous_pf _).comp continuous_fst).mul
      ((continuous_pf _).comp continuous_snd)).mul (hv.sub hTc)),
      int_phipsi_zero ha hb hφ hψ hv hi hj⟩
  have mono : ∀ k < m₁ + 1, ∀ l < m₂ + 1, ZI (rect x₀ a y₀ b) (fun z =>
      (z.1 : ℂ) ^ k * (z.2 : ℂ) ^ l * (v z - tP x₀ a y₀ b (m₁ + 1) (m₂ + 1) φ ψ v z)) := by
    intro k hk l hl
    refine ZI.congr (ZI.sum (Finset.range (m₁ + 1)) _ fun i hi =>
      ZI.sum (Finset.range (m₂ + 1)) _ fun j hj =>
        ZI.const_mul ((pip x₀ a (φ i) (X ^ k) : ℂ) * (pip y₀ b (ψ j) (X ^ l) : ℂ))
          (base i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj))) ?_
    intro z
    rw [pow_eq_sum_pf hφ hk z.1, pow_eq_sum_pf hψ hl z.2, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine (ZI.congr (ZI.sum (Finset.range (m₁ + 1)) _ fun k hk =>
    ZI.sum (Finset.range (m₂ + 1)) _ fun l hl =>
      ZI.const_mul (conj (d k l)) (mono k (Finset.mem_range.1 hk) l (Finset.mem_range.1 hl))) ?_).2
  intro z
  rw [hd z]
  simp only [map_sum, map_mul, map_pow, Complex.conj_ofReal, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma IsTensorPoly.congr {m₁ m₂ : ℕ} {P Q : ℝ × ℝ → ℂ} (h : IsTensorPoly m₁ m₂ P)
    (e : ∀ z, P z = Q z) : IsTensorPoly m₁ m₂ Q :=
  let ⟨c, hc⟩ := h
  ⟨c, fun z => (e z).symm.trans (hc z)⟩

lemma isTensorPoly_tP {m₁ m₂ : ℕ} (hφ : IsONB x₀ a (m₁ + 1) φ) (hψ : IsONB y₀ b (m₂ + 1) ψ) :
    IsTensorPoly m₁ m₂ (tP x₀ a y₀ b (m₁ + 1) (m₂ + 1) φ ψ v) := by
  refine IsTensorPoly.congr (IsTensorPoly.sum (Finset.range (m₁ + 1)) _ fun i hi =>
    IsTensorPoly.sum (Finset.range (m₂ + 1)) _ fun j hj =>
      (isTensorPoly_pf_mul (φ i) (ψ j) (hφ.deg i (Finset.mem_range.1 hi))
        (hψ.deg j (Finset.mem_range.1 hj))).const_mul (cc x₀ a y₀ b φ ψ v i j)) ?_
  intro z
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end ortho

section reduce

lemma ae_fst_ne (c : ℝ) : ∀ᵐ z : ℝ × ℝ, z.1 ≠ c := by
  have h0 : (volume : Measure (ℝ × ℝ)) ({c} ×ˢ univ) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro z hz
  exact Set.mem_prod.2 ⟨mem_singleton_iff.2 (not_not.1 hz), mem_univ _⟩

lemma ae_snd_ne (c : ℝ) : ∀ᵐ z : ℝ × ℝ, z.2 ≠ c := by
  have h0 : (volume : Measure (ℝ × ℝ)) (univ ×ˢ {c}) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro z hz
  exact Set.mem_prod.2 ⟨mem_univ _, mem_singleton_iff.2 (not_not.1 hz)⟩

lemma lip_clamp (lo hi : ℝ) : LipschitzWith 1 (fun x : ℝ => max lo (min x hi)) :=
  (LipschitzWith.id.min_const hi).const_max lo

lemma clamp_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : max lo (min x hi) ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

lemma clamp_eq {lo hi x : ℝ} (hx : x ∈ Icc lo hi) : max lo (min x hi) = x := by
  rw [min_eq_left hx.2, max_eq_right hx.1]

end reduce

/-- **Tensor Poincaré on a rectangle.** The L² projection `P` of a Lipschitz `v` onto tensor polynomials of
bidegree `≤ (m₁, m₂)` on `R = [x₀, x₀+a] × [y₀, y₀+b]` has
`∫_R ‖v - P‖² ≤ (a²/M₁) ∫_R ‖∂₁v‖² + (b²/M₂) ∫_R ‖∂₂v‖²` whenever the one-dimensional projection
Poincaré inequality holds with constants `M₁` (degree `m₁`) and `M₂` (degree `m₂`). -/
theorem tensor_poincare {m₁ m₂ : ℕ} {M₁ M₂ : ℝ} (h₁ : ProjPoincare m₁ M₁) (h₂ : ProjPoincare m₂ M₂)
    (_hM₁ : 0 < M₁) (_hM₂ : 0 < M₂) {x₀ y₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (v : ℝ × ℝ → ℂ) (hv : ∃ K, LipschitzOnWith K v (Icc x₀ (x₀ + a) ×ˢ Icc y₀ (y₀ + b))) :
    ∃ P : ℝ × ℝ → ℂ,
      IsTensorPoly m₁ m₂ P ∧
      (∀ Q, IsTensorPoly m₁ m₂ Q →
        ∫ z in Icc x₀ (x₀ + a) ×ˢ Icc y₀ (y₀ + b), conj (Q z) * (v z - P z) = 0) ∧
      ∫ z in Icc x₀ (x₀ + a) ×ˢ Icc y₀ (y₀ + b), ‖v z - P z‖ ^ 2 ≤
        a ^ 2 / M₁ * (∫ z in Icc x₀ (x₀ + a) ×ˢ Icc y₀ (y₀ + b), ‖fderiv ℝ v z (1, 0)‖ ^ 2) +
        b ^ 2 / M₂ * ∫ z in Icc x₀ (x₀ + a) ×ˢ Icc y₀ (y₀ + b), ‖fderiv ℝ v z (0, 1)‖ ^ 2 := by
  obtain ⟨φ, hφ⟩ := exists_onb (x₀ := x₀) ha (m₁ + 1)
  obtain ⟨ψ, hψ⟩ := exists_onb (x₀ := y₀) hb (m₂ + 1)
  obtain ⟨K, hK⟩ := hv
  -- the clamped field: globally Lipschitz, equal to `v` on `R`
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ → ℂ,
      w = fun z => v (max x₀ (min z.1 (x₀ + a)), max y₀ (min z.2 (y₀ + b))) := ⟨_, rfl⟩
  have hE : LipschitzWith (max (1 * 1) (1 * 1)) fun z : ℝ × ℝ =>
      (max x₀ (min z.1 (x₀ + a)), max y₀ (min z.2 (y₀ + b))) :=
    ((lip_clamp _ _).comp LipschitzWith.prod_fst).prodMk ((lip_clamp _ _).comp LipschitzWith.prod_snd)
  have hwL : LipschitzWith (K * max (1 * 1) (1 * 1)) w := by
    rw [hw, ← lipschitzOnWith_univ]
    exact hK.comp hE.lipschitzOnWith fun z _ =>
      ⟨clamp_mem (by linarith) _, clamp_mem (by linarith) _⟩
  have hagree : ∀ z ∈ rect x₀ a y₀ b, w z = v z := by
    intro z hz
    rw [hw]; simp only
    rw [clamp_eq hz.1, clamp_eq hz.2]
  have hR : MeasurableSet (rect x₀ a y₀ b) := measurableSet_Icc.prod measurableSet_Icc
  have hfd : ∀ e : ℝ × ℝ, ∫ z in rect x₀ a y₀ b, ‖fderiv ℝ w z e‖ ^ 2
      = ∫ z in rect x₀ a y₀ b, ‖fderiv ℝ v z e‖ ^ 2 := by
    intro e
    refine setIntegral_congr_ae hR ?_
    filter_upwards [ae_fst_ne x₀, ae_fst_ne (x₀ + a), ae_snd_ne y₀, ae_snd_ne (y₀ + b)]
      with z h1 h2 h3 h4 hz
    have hU : Ioo x₀ (x₀ + a) ×ˢ Ioo y₀ (y₀ + b) ∈ nhds z :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm h1), lt_of_le_of_ne hz.1.2 h2⟩,
         ⟨lt_of_le_of_ne hz.2.1 (Ne.symm h3), lt_of_le_of_ne hz.2.2 h4⟩⟩
    have hev : w =ᶠ[nhds z] v := Filter.eventually_of_mem hU fun u hu =>
      hagree u ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩
    rw [hev.fderiv_eq]
  refine ⟨tP x₀ a y₀ b (m₁ + 1) (m₂ + 1) φ ψ w, isTensorPoly_tP hφ hψ, fun Q hQ => ?_, ?_⟩
  · have := ortho_tP ha.le hb.le hφ hψ hwL.continuous Q hQ
    rw [← this]
    refine setIntegral_congr_fun hR fun z hz => ?_
    simp only [hagree z hz]
  · have hc := core_ineq h₁ h₂ ha hb hφ hψ hwL
    rw [hfd, hfd] at hc
    refine le_of_eq_of_le ?_ hc
    refine setIntegral_congr_fun hR fun z hz => ?_
    simp only [hagree z hz]

end Karman.Wake.Poinc

#print axioms Karman.Wake.Poinc.tensor_poincare
