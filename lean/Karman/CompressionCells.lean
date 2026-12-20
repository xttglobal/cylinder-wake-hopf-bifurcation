import Karman.CompressionBound

/-! # The compression integral is the sum of the cell-polynomial integrals

`notes/lean/compressed-trials-spec.md`, "Helper finding: the certified compression integral". On the open cell
`(bx i, bx (i+1)) × (θk j, θk (j+1))` (`i < 536`, `j < 49`) the trial stream `trialPsi d` is the cell polynomial
`P(ξ, θ) = Σ_{α,β<8} c_{αβ} p_α(ξ) q_β(θ)` of `trialPsi_cell`, so the fderiv-defined `lapLP`, `dξ`, `dθ` of
`StreamNorm` are the polynomial `P_ξξ + P_θθ`, `P_ξ`, `P_θ` there; the knot lines are null. Hence

  `progNorm2 d = Σ_{i<536} Σ_{j<49} ∫_{cell (i,j)} e^{−2 bx i} |P_ξξ + P_θθ|² + .035 (|P_ξ|² + |P_θ|²)`
  (`progNorm2_eq_cellSum`),

the quantity the kernel `modes.cpp:compression` encloses cell by cell. `hCompression_of_cellSum` restates the
`hCompression` clause of `cylinder_wake` with that sum as the (b) premise.

* `pk t i α k` is the `k`-th derivative of the shape `α` placed on cell `i` of the knot vector `t`:
  `mult α h / h^k · (dco^[k] (coef α))((x − t i)/h)`, an explicit polynomial (`Hermite1D.piece`).
* `Qf F G c w = Σ_{α,β<8} c α β · F α (Re w) · G β (Im w)`; `hasFDerivAt_Qf` is its first derivative and
  `lapLP_of_eq_Qf` etc. read off `lapLP`, `dξ`, `dθ` of any function equal to `Qf` near `w`.
-/

noncomputable section
namespace Karman.Wake
namespace Compression
open MeasureTheory Set Filter TrialData TrialStream Hermite1D
open scoped Topology Real

/-! ## Tensor sums of one-dimensional functions and their derivatives -/

/-- `Re` and `Im` as `ℝ`-linear maps `ℂ → ℂ`. -/
def reC : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
def imC : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM

@[simp] lemma reC_apply (u : ℂ) : reC u = (u.re : ℂ) := rfl
@[simp] lemma imC_apply (u : ℂ) : imC u = (u.im : ℂ) := rfl

/-- `Σ_{α,β<8} c α β · F α (Re w) · G β (Im w)`. -/
def Qf (F G : ℕ → ℝ → ℝ) (c : ℕ → ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑ α ∈ Finset.range 8, ∑ β ∈ Finset.range 8, c α β * ((F α w.re * G β w.im : ℝ) : ℂ)

theorem hasFDerivAt_Qf {F F' G G' : ℕ → ℝ → ℝ} (hF : ∀ α x, HasDerivAt (F α) (F' α x) x)
    (hG : ∀ β x, HasDerivAt (G β) (G' β x) x) (c : ℕ → ℕ → ℂ) (w : ℂ) :
    HasFDerivAt (Qf F G c) (Qf F' G c w • reC + Qf F G' c w • imC) w := by
  have term : ∀ α β, HasFDerivAt (fun w : ℂ => c α β * ((F α w.re * G β w.im : ℝ) : ℂ))
      (c α β • Complex.ofRealCLM.comp
        (F α w.re • (G' β w.im • Complex.imCLM) + G β w.im • (F' α w.re • Complex.reCLM))) w := by
    intro α β
    have h1 : HasFDerivAt (fun w : ℂ => F α w.re) (F' α w.re • Complex.reCLM) w :=
      (hF α w.re).comp_hasFDerivAt w Complex.reCLM.hasFDerivAt
    have h2 : HasFDerivAt (fun w : ℂ => G β w.im) (G' β w.im • Complex.imCLM) w :=
      (hG β w.im).comp_hasFDerivAt w Complex.imCLM.hasFDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp w (h1.mul h2)).const_mul (c α β)
  have hs := HasFDerivAt.sum (u := Finset.range 8) fun α _ =>
    HasFDerivAt.sum (u := Finset.range 8) fun β _ => term α β
  refine (hs.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  · refine ContinuousLinearMap.ext fun u => ?_
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, reC_apply, imC_apply, Qf,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    push_cast; ring
  · rfl

theorem fderiv_Qf {F F' G G' : ℕ → ℝ → ℝ} (hF : ∀ α x, HasDerivAt (F α) (F' α x) x)
    (hG : ∀ β x, HasDerivAt (G β) (G' β x) x) (c : ℕ → ℕ → ℂ) :
    fderiv ℝ (Qf F G c) = fun w => Qf F' G c w • reC + Qf F G' c w • imC :=
  funext fun w => (hasFDerivAt_Qf hF hG c w).fderiv

/-- Read-off of `dξ`, `dθ`, `lapLP` for a function equal to a tensor sum near `w`. -/
theorem derivs_of_eq_Qf {Ψ : ℂ → ℂ} {F F' F'' G G' G'' : ℕ → ℝ → ℝ}
    (hF : ∀ α x, HasDerivAt (F α) (F' α x) x) (hF' : ∀ α x, HasDerivAt (F' α) (F'' α x) x)
    (hG : ∀ β x, HasDerivAt (G β) (G' β x) x) (hG' : ∀ β x, HasDerivAt (G' β) (G'' β x) x)
    (c : ℕ → ℕ → ℂ) {w : ℂ} (hw : Ψ =ᶠ[𝓝 w] Qf F G c) :
    dξ Ψ w = Qf F' G c w ∧ dθ Ψ w = Qf F G' c w ∧
      lapLP Ψ w = Qf F'' G c w + Qf F G'' c w := by
  have h1 : fderiv ℝ Ψ =ᶠ[𝓝 w] fun w => Qf F' G c w • reC + Qf F G' c w • imC := by
    rw [← fderiv_Qf hF hG c]; exact hw.fderiv
  have hD := ((hasFDerivAt_Qf hF' hG c w).smul_const reC).add
    ((hasFDerivAt_Qf hF hG' c w).smul_const imC)
  have h2 : fderiv ℝ (fderiv ℝ Ψ) w = _ := (hD.congr_of_eventuallyEq h1).fderiv
  have h0 : fderiv ℝ Ψ w = Qf F' G c w • reC + Qf F G' c w • imC := h1.eq_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · simp [dξ, h0]
  · simp [dθ, h0]
  · simp [lapLP, h2]

/-! ## The cell polynomials -/

/-- The `k`-th derivative of shape `α` placed on cell `i` of the knot vector `t`:
`mult α h / h^k · (dco^[k] (coef α))((x − t i)/h)`, `h = t (i+1) − t i`. -/
def pk (t : ℕ → ℝ) (i α k : ℕ) (x : ℝ) : ℝ :=
  piece (t i) (hk t i) (mult α (hk t i) / hk t i ^ k) (dco^[k] (coef α)) x

theorem pk_hasDerivAt (t : ℕ → ℝ) (i k α : ℕ) (x : ℝ) :
    HasDerivAt (pk t i α k) (pk t i α (k + 1) x) x := by
  have h := hasDerivAt_piece (t i) (hk t i) (mult α (hk t i) / hk t i ^ k) (dco^[k] (coef α)) x
  have e : pk t i α (k + 1) x =
      piece (t i) (hk t i) (mult α (hk t i) / hk t i ^ k / hk t i) (dco (dco^[k] (coef α))) x := by
    rw [pk, Function.iterate_succ_apply', pow_succ, div_div]
  rw [e]; exact h

theorem pk_zero (t : ℕ → ℝ) (i α : ℕ) (x : ℝ) :
    pk t i α 0 x = shapeH α (hk t i) ((x - t i) / hk t i) := by
  rw [← cellFn_eq_shapeH]; simp [pk, cellFn]

/-- The coefficients of cell `(i, j)`. -/
def cellCoef (d : ℕ → ℂ) (i j : ℕ) (α β : ℕ) : ℂ := coefAt d (localDof i α) (localDof j β)

/-- The derivative `∂_ξ^k ∂_θ^l` of the cell polynomial of cell `(i, j)` at `(ξ, θ)`. -/
def cellPoly (d : ℕ → ℂ) (i j k l : ℕ) (ξ θ : ℝ) : ℂ :=
  ∑ α ∈ Finset.range 8, ∑ β ∈ Finset.range 8,
    cellCoef d i j α β * ((pk bx i α k ξ * pk θk j β l θ : ℝ) : ℂ)

/-- The kernel's density on cell `(i, j)`: `e^{−2 bx i} |P_ξξ + P_θθ|² + .035 (|P_ξ|² + |P_θ|²)`. -/
def cellDensity (d : ℕ → ℂ) (i j : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-2 * bx i) * ‖cellPoly d i j 2 0 p.1 p.2 + cellPoly d i j 0 2 p.1 p.2‖ ^ 2 +
    0.035 * (‖cellPoly d i j 1 0 p.1 p.2‖ ^ 2 + ‖cellPoly d i j 0 1 p.1 p.2‖ ^ 2)

/-- The open cell `(bx i, bx (i+1)) × (θk j, θk (j+1))`. -/
def cellRect (i j : ℕ) : Set (ℝ × ℝ) := Ioo (bx i) (bx (i + 1)) ×ˢ Ioo (θk j) (θk (j + 1))

/-- The sum over the trial mesh of the cell integrals of the kernel's density. -/
def cellSum (d : ℕ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range 536, ∑ j ∈ Finset.range 49, ∫ p in cellRect i j, cellDensity d i j p

theorem θk_nonneg {j : ℕ} (hj : j ≤ 49) : 0 ≤ θk j := by
  have := t_mono θk_strict (Nat.zero_le j) hj; rwa [θk_zero] at this

theorem θk_le_pi {j : ℕ} (hj : j ≤ 49) : θk j ≤ π := by
  have := t_mono θk_strict hj le_rfl; rwa [θk_last] at this

/-- On the open cell, `trialPsi d` is the tensor sum of the cell polynomials near every point. -/
theorem trialPsi_eventually_cell (d : ℕ → ℂ) {i j : ℕ} (hi : i < 536) (hj : j < 49) {w : ℂ}
    (hw : (w.re, w.im) ∈ cellRect i j) :
    trialPsi d =ᶠ[𝓝 w] Qf (fun α => pk bx i α 0) (fun β => pk θk j β 0) (cellCoef d i j) := by
  have ho : IsOpen {v : ℂ | (v.re, v.im) ∈ cellRect i j} :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage (Complex.continuous_re.prodMk Complex.continuous_im)
  filter_upwards [ho.mem_nhds hw] with v hv
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
  have hρ : TrialAngular.rho v.im = v.im := by
    rw [TrialAngular.rho_eq_abs (by linarith [θk_nonneg hj.le, Real.pi_pos])
      (by linarith [θk_le_pi (show j + 1 ≤ 49 by omega)]), abs_of_nonneg (by linarith [θk_nonneg hj.le])]
  rw [trialPsi_cell d hi hj ⟨h1.le, h2.le⟩ (by rw [hρ]; exact ⟨h3.le, h4.le⟩), hρ, Qf]
  simp only [pk_zero, cellCoef]

theorem cellIdx_of_mem {i : ℕ} (hi : i < 536) {ξ : ℝ} (h : ξ ∈ Ioo (bx i) (bx (i + 1))) : cellIdx ξ = i := by
  classical
  unfold cellIdx
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by omega, fun _ => h.1.le, fun n hn hn' hP => ?_⟩
  have := t_mono bx_strict (show i + 1 ≤ n by omega) hn'
  linarith [h.2]

/-- On every open cell, the density of `progNorm2` is the kernel's cell density. -/
theorem progDensity_eq_cell (d : ℕ → ℂ) {i j : ℕ} (hi : i < 536) (hj : j < 49) {p : ℝ × ℝ}
    (hp : p ∈ cellRect i j) : progDensity (trialPsi d) p = cellDensity d i j p := by
  set w : ℂ := p.1 + p.2 * Complex.I
  have hw : (w.re, w.im) ∈ cellRect i j := by simpa [w] using hp
  obtain ⟨e1, e2, e3⟩ := derivs_of_eq_Qf (pk_hasDerivAt bx i 0) (pk_hasDerivAt bx i 1)
    (pk_hasDerivAt θk j 0) (pk_hasDerivAt θk j 1) (cellCoef d i j) (trialPsi_eventually_cell d hi hj hw)
  have hl : leftKnot p.1 = bx i := by rw [leftKnot, cellIdx_of_mem hi hp.1]
  have hre : w.re = p.1 := by simp [w]
  have him : w.im = p.2 := by simp [w]
  simp only [progDensity, cellDensity, hl]
  rw [show ((p.1 : ℂ) + p.2 * Complex.I) = w from rfl, e1, e2, e3]
  simp only [Qf, cellPoly, hre, him]

/-! ## The rectangle is the union of the open cells up to a null set -/

theorem disjoint_Ioo_cells {t : ℕ → ℝ} {n : ℕ} (ht : ∀ j < n, t j < t (j + 1)) {i i' : ℕ} (hne : i ≠ i')
    (hi : i < n) (hi' : i' < n) : Disjoint (Ioo (t i) (t (i + 1))) (Ioo (t i') (t (i' + 1))) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := t_mono ht (show i + 1 ≤ i' by omega) hi'.le
    exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
  · have := t_mono ht (show i' + 1 ≤ i by omega) hi.le
    exact Set.disjoint_left.2 fun x hx hx' => by linarith [hx.1, hx'.2]

theorem volume_prod_Ioo_lt_top (a b c e : ℝ) : volume (Ioo a b ×ˢ Ioo c e : Set (ℝ × ℝ)) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- A point of `(t 0, t n)` that is no knot lies in an open cell. -/
theorem exists_open_cell {t : ℕ → ℝ} {n : ℕ} (hn : 0 < n) {y : ℝ}
    (hy : y ∈ Ioo (t 0) (t n)) (hk : y ∉ Set.range t) : ∃ i < n, y ∈ Ioo (t i) (t (i + 1)) := by
  obtain ⟨i, hi, h1, h2⟩ := exists_cell (t := t) (n := n) hn ⟨hy.1.le, hy.2.le⟩
  refine ⟨i, hi, lt_of_le_of_ne h1 fun e => hk ⟨i, e⟩, lt_of_le_of_ne h2 fun e => hk ⟨i + 1, e.symm⟩⟩

theorem ξL_eq : ξL = bx 536 := rfl

set_option linter.constructorNameAsVariable false in
/-- The integral over `(0, ξL) × (0, π)` is the sum of the integrals over the open cells. -/
theorem integral_rect_eq_cells {f : ℝ × ℝ → ℝ} (hf : ∀ i < 536, ∀ j < 49, IntegrableOn f (cellRect i j)) :
    ∫ p in Ioo 0 ξL ×ˢ Ioo 0 π, f p =
      ∑ i ∈ Finset.range 536, ∑ j ∈ Finset.range 49, ∫ p in cellRect i j, f p := by
  set T := Finset.range 536 ×ˢ Finset.range 49
  set s : ℕ × ℕ → Set (ℝ × ℝ) := fun q => cellRect q.1 q.2
  have hsub : (⋃ q ∈ T, s q) ⊆ Ioo 0 ξL ×ˢ Ioo 0 π := by
    intro p hp
    simp only [Set.mem_iUnion, T, s, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨i, j⟩, ⟨hi, hj⟩, ⟨h1, h2⟩, h3, h4⟩ := hp
    have a1 := t_mono bx_strict (Nat.zero_le i) (show i ≤ 536 by omega)
    have a2 := t_mono bx_strict (show i + 1 ≤ 536 by omega) le_rfl
    rw [bx_zero] at a1
    exact ⟨⟨by linarith, by rw [ξL_eq]; linarith⟩, by linarith [θk_nonneg (show j ≤ 49 by omega)],
      by linarith [θk_le_pi (show j + 1 ≤ 49 by omega)]⟩
  have hnull : volume ((Ioo 0 ξL ×ˢ Ioo 0 π) \ ⋃ q ∈ T, s q) = 0 := by
    have hN : volume ((Set.range bx ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ Set.range θk)) = 0 := by
      refine measure_union_null ?_ ?_ <;> rw [Measure.volume_eq_prod, Measure.prod_prod]
      · rw [(Set.countable_range bx).measure_zero, zero_mul]
      · rw [(Set.countable_range θk).measure_zero, mul_zero]
    refine measure_mono_null (fun p hp => ?_) hN
    obtain ⟨⟨h1, h2⟩, hU⟩ := hp
    by_contra hc
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or] at hc
    obtain ⟨i, hi, hci⟩ := exists_open_cell (t := bx) (n := 536) (by norm_num) (by rw [bx_zero]; exact h1) hc.1
    obtain ⟨j, hj, hcj⟩ := exists_open_cell (t := θk) (n := 49) (by norm_num)
      (by rw [θk_zero, θk_last]; exact h2) hc.2
    exact hU (Set.mem_biUnion (x := (i, j)) (by simp [T, hi, hj]) ⟨hci, hcj⟩)
  have hae : (Ioo 0 ξL ×ˢ Ioo 0 π : Set (ℝ × ℝ)) =ᵐ[volume] ⋃ q ∈ T, s q :=
    ae_eq_set.2 ⟨hnull, by rw [Set.diff_eq_empty.2 hsub, measure_empty]⟩
  rw [setIntegral_congr_set hae, integral_biUnion_finset T (s := s) (fun q _ =>
      measurableSet_Ioo.prod measurableSet_Ioo) ?_ ?_, Finset.sum_product]
  · intro q hq q' hq' hne
    simp only [T, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hq hq'
    simp only [Function.onFun, s, cellRect]
    rw [Set.disjoint_prod]
    by_cases h1 : q.1 = q'.1
    · right
      exact disjoint_Ioo_cells θk_strict (fun e => hne (Prod.ext h1 e)) hq.2 hq'.2
    · left
      exact disjoint_Ioo_cells bx_strict h1 hq.1 hq'.1
  · intro q hq
    simp only [T, Finset.mem_product, Finset.mem_range] at hq
    exact hf q.1 hq.1 q.2 hq.2

/-- **The compression integral is the sum over the trial mesh of the cell-polynomial integrals.** -/
theorem progNorm2_eq_cellSum (d : ℕ → ℂ) : progNorm2 d = cellSum d := by
  rw [progNorm2, integral_rect_eq_cells fun i _ j _ =>
    integrableOn_progDensity (trial_streamHyp d) _ (volume_prod_Ioo_lt_top _ _ _ _)]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp =>
    progDensity_eq_cell d (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hp

/-- **`hCompression` from the six certified cell sums** (the kernel's quantity, cell by cell). -/
theorem hCompression_of_cellSum (A : TrialArchive) (C : Compressed.CompressedArchive)
    (hb : ∀ l ≤ 1, ∀ j ∈ [0,1,3], cellSum (compDiff A C l j) < nano l j ^ 2) :
    ∀ l ≤ 1, ∀ j ∈ [0,1,3], ‖trialV A l j - Compressed.C0 C l j‖ < nano l j :=
  hCompression_of_progNorm2 A C fun l hl j hj => by rw [progNorm2_eq_cellSum]; exact hb l hl j hj

end Compression
end Karman.Wake

#print axioms Karman.Wake.Compression.progNorm2_eq_cellSum
#print axioms Karman.Wake.Compression.hCompression_of_cellSum
