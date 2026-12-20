import Karman.SepRows
import Karman.HQGeneral

/-! # The flat form of the row representer (factorisation FS3)

`notes/lean/factorisation-spec.md` §§2, 5, 6 (FS3) and `notes/lean/factorisation/channels.md` §3 (the rows).
The separation program (`../karman` 26d4411, `rigour/certificates/oscillation/proof/element.cpp:prepare`, rows
block) puts into components 1, 2 of its flat field the row part `−k(y f₇ − z f₈)`, `−k(y f₈ + z f₇)`,
`k = κ^{-1/2}`, `f₇ = e^{−ξ} sin θ`, `f₈ = e^{−ξ} cos θ`, `(y, z)` the row's Cartesian weight on its cell.

1. `rowYZ T a ξ θ i` (`rowY`, `rowZ` its components): `(y, z)(ξ, θ) = Σ_p a_p Σ_ix Y_{ix,p} L_ix(ξ, θ)`,
   summed over the kind-1 cells `p.1` with the indicator of the closed cell `[ξ₀, ξ₀+a] × [θ₀, θ₀+b]` (equal to
   "the cell of `(ξ, θ)`" off the cell edges, a null set); `a` indexed by `Fintype.equivFin` as in
   `adjoint_lamL_apply`. `rowFlat T κ a = (0, −k e^{−ξ}(y sin θ − z cos θ), −k e^{−ξ}(y cos θ + z sin θ))`;
   `rowFlat_slots` displays it as `(0, −k(y f₇ − z f₈), −k(y f₈ + z f₇))`.
2. **The bridge** (`flatFeature_rowFlat`, `flatFeatureO_rowFlat`), under `0 ≤ θ₀` for every cell (with the
   standing `hθ`: `θ₀ + b ≤ π`), so every cell lies in the closed upper half strip:
     `flatFeature (rowFlat a) = −2^{-1/2} • rowRep (a, −a)`,  `flatFeatureO (rowFlat a) = −2^{-1/2} • rowRep (a, a)`.
   Derivation of the constants (pointwise, off the axis; `ξ + iθ = log z`, `E = e^{−ξ}`,
   `z⁻¹ = E(cos θ − i sin θ)`, `c₂ = 2^{-1/2}`). `velFnFull G = c₂(E(sin θ G₁ + cos θ G₂), −E(cos θ G₁ − sin θ G₂))`.
   Upper half (`θ > 0`, both extensions read `F` at `(ξ, θ)` with sign `+1`): with `F₁ = −kE(y s − z c)`,
   `F₂ = −kE(y c + z s)` this is `−c₂ k E² (y, z)(ξ, θ)` (`s² + c² = 1`), i.e. `−c₂ k · Σ_p a_p rowW_p(x)`
   (`rowW_p = e^{−2ξ} Σ Y L` on `lp(cell)`, `E² = e^{−2ξ}`). Lower half (`θ < 0`, `t = −θ`): the even extension
   (`F₁` even, `F₂` odd) gives `c₂ k E² (y, −z)(ξ, t)`; since `reflM g (x) = (g₀, −g₁)(x₁, −x₂)` and
   `g(x₁, −x₂) = E²(y, z)(ξ, t)`, this is `c₂ k · reflM(Σ a_p rowW_p)(x) = −c₂ k · reflM(Σ (−a_p) rowW_p)(x)`.
   The odd extension (`F₁` odd, `F₂` even) gives the negative, `−c₂ k · reflM(Σ a_p rowW_p)(x)`. Since the cells
   lie in `x₂ ≥ 0`, `rowW_p` vanishes for `x₂ < 0` and `reflM rowW_p` for `x₂ > 0`, and
   `lamL† (u, v) = Σ u_p rowW_p + reflM(Σ v_p rowW_p)` (`adjoint_lamL_appendL`); the curl slots vanish. Hence
   `c = c' = −c₂ = −2^{-1/2}`, with `(a, −a)` for the even sector and `(a, a)` for the odd one.
3. `inner_flatFeatureFull`: `⟪flatFeatureFull F, flatFeatureFull G⟫ = ½ ∫_{0<ξ, −π<θ<π} Σ_s conj F_s G_s`;
   `norm_flatFeature_half` (`FL2 F`) and `norm_flatFeatureO_half` (`FL2Full (flatOddExt F)`):
   `‖·‖² = ∫_{(0,∞)×(0,π)} Σ_s |F_s|² dξ dθ` (the ½ of the full strip against the two mirror halves;
   `integral_halfStrip_fold`, no integrability hypothesis: both sides vanish together).

So `‖flatFeature (rowFlat a)‖² = ½ ‖rowRep (a, −a)‖² = κ⁻¹‖Σ a_p rowW_p‖²`: the program's row slots on the
half strip represent `−2^{-1/2}` times Lean's rows at `(a, ∓a)`, no other multiple.

Control: `controls/SepRowFlatFail.lean` (the even bridge with `2c`; slot 1 with `f₇ ↔ f₈`).
-/

noncomputable section
namespace Karman.Wake
namespace LowCells
open MeasureTheory Set Filter
open scoped ComplexConjugate
open VK

/-! ## 1. Finite sums in L² -/

lemma coeFn_finsetSum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → Lp E 2 μ) : ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero E 2 μ
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (f j) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

/-! ## 2. The program's row weight `(y, z)` and the row slots -/

section Weight
variable (T : Table)

/-- The cell `[ξ₀, ξ₀ + a] × [θ₀, θ₀ + b]` of cell `c`, in `(ξ, θ)`. -/
abbrev cellBoxQ (c : Fin T.nc) : Set (ℝ × ℝ) :=
  cellQ (LogPolar.boxXi T.bx (T.box c)) (LogPolar.boxA T.bx (T.box c)) (LogPolar.boxTh T.bt (T.box c))
    (LogPolar.boxB T.bt (T.box c))

/-- The Cartesian weight of the row `p = (c, j)` at `q = (ξ, θ)`: `Σ_ix Y_{ix,j} L_ix(q)` on the cell `c`
when `c` is of kind ≥ 1, `0` off the cell and on kind-0 cells. Component `0` is `y`, component `1` is `z`. -/
def rowWt (p : RowIdx T) (q : ℝ × ℝ) (i : Idx) : ℝ :=
  if T.kind p.1 = true then
    (cellBoxQ T p.1).indicator (fun q => ∑ ix, (T.cert p.1).Y ix p.2 *
      LogPolar.cellL (LogPolar.boxXi T.bx (T.box p.1)) (LogPolar.boxA T.bx (T.box p.1))
        (LogPolar.boxTh T.bt (T.box p.1)) (LogPolar.boxB T.bt (T.box p.1)) (T.cert p.1).m₁ (T.cert p.1).m₂
        ix q i) q
  else 0

/-- **The row weight of a row vector** `a ∈ ℂ^{nrow}` (indexed by `Fintype.equivFin`, as in
`adjoint_lamL_apply`): `(y, z)(ξ, θ) = Σ_p a_p Σ_ix Y_{ix,p} L_ix(ξ, θ)`, component `0` = `y`, `1` = `z`. -/
def rowYZ (a : EuclideanSpace ℂ (Fin (nrow T))) (ξ θ : ℝ) (i : Idx) : ℂ :=
  ∑ p : RowIdx T, a (Fintype.equivFin (RowIdx T) p) * (rowWt T p (ξ, θ) i : ℂ)

/-- `y`. -/
abbrev rowY (a : EuclideanSpace ℂ (Fin (nrow T))) (ξ θ : ℝ) : ℂ := rowYZ T a ξ θ 0

/-- `z`. -/
abbrev rowZ (a : EuclideanSpace ℂ (Fin (nrow T))) (ξ θ : ℝ) : ℂ := rowYZ T a ξ θ 1

/-- The program's channel `f₇ = e^{−ξ} sin θ`. -/
def sepF7 (ξ θ : ℝ) : ℂ := ((Real.exp (-ξ) * Real.sin θ : ℝ) : ℂ)

/-- The program's channel `f₈ = e^{−ξ} cos θ`. -/
def sepF8 (ξ θ : ℝ) : ℂ := ((Real.exp (-ξ) * Real.cos θ : ℝ) : ℂ)

/-- `k = κ^{-1/2}`. -/
def kInv (κ : ℝ) : ℂ := (((Real.sqrt κ)⁻¹ : ℝ) : ℂ)

/-- **The row part of the program's flat field**:
`(0, −κ^{-1/2} e^{−ξ}(y sin θ − z cos θ), −κ^{-1/2} e^{−ξ}(y cos θ + z sin θ))`. -/
def rowFlat (κ : ℝ) (a : EuclideanSpace ℂ (Fin (nrow T))) : Stress.Flat :=
  ![fun _ _ => 0,
    fun ξ θ => -kInv κ * ((Real.exp (-ξ) : ℝ) : ℂ) *
      (rowY T a ξ θ * ((Real.sin θ : ℝ) : ℂ) - rowZ T a ξ θ * ((Real.cos θ : ℝ) : ℂ)),
    fun ξ θ => -kInv κ * ((Real.exp (-ξ) : ℝ) : ℂ) *
      (rowY T a ξ θ * ((Real.cos θ : ℝ) : ℂ) + rowZ T a ξ θ * ((Real.sin θ : ℝ) : ℂ))]

/-- **The row slots, in the program's form** (`element.cpp:prepare`, rows block): component 0 is `0`,
components 1, 2 are `−k(y f₇ − z f₈)` and `−k(y f₈ + z f₇)`, `k = κ^{-1/2}`. -/
theorem rowFlat_slots (κ : ℝ) (a : EuclideanSpace ℂ (Fin (nrow T))) (ξ θ : ℝ) :
    rowFlat T κ a 0 ξ θ = 0 ∧
      rowFlat T κ a 1 ξ θ = -kInv κ * (rowY T a ξ θ * sepF7 ξ θ - rowZ T a ξ θ * sepF8 ξ θ) ∧
      rowFlat T κ a 2 ξ θ = -kInv κ * (rowY T a ξ θ * sepF8 ξ θ + rowZ T a ξ θ * sepF7 ξ θ) := by
  refine ⟨rfl, ?_, ?_⟩
  · change -kInv κ * ((Real.exp (-ξ) : ℝ) : ℂ) *
      (rowY T a ξ θ * ((Real.sin θ : ℝ) : ℂ) - rowZ T a ξ θ * ((Real.cos θ : ℝ) : ℂ)) = _
    simp only [sepF7, sepF8, Complex.ofReal_mul]
    ring
  · change -kInv κ * ((Real.exp (-ξ) : ℝ) : ℂ) *
      (rowY T a ξ θ * ((Real.cos θ : ℝ) : ℂ) + rowZ T a ξ θ * ((Real.sin θ : ℝ) : ℂ)) = _
    simp only [sepF7, sepF8, Complex.ofReal_mul]
    ring

lemma rowYZ_neg_arg (hup : ∀ c, 0 ≤ LogPolar.boxTh T.bt (T.box c)) (a : EuclideanSpace ℂ (Fin (nrow T)))
    {ξ θ : ℝ} (hθ : θ < 0) (i : Idx) : rowYZ T a ξ θ i = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  have : rowWt T p (ξ, θ) i = 0 := by
    unfold rowWt
    split_ifs
    · refine indicator_of_notMem (fun h => ?_) _
      have := h.2.1
      linarith [hup p.1]
    · rfl
  rw [this, Complex.ofReal_zero, mul_zero]

lemma rowYZ_neg (a : EuclideanSpace ℂ (Fin (nrow T))) (ξ θ : ℝ) (i : Idx) :
    rowYZ T (-a) ξ θ i = -rowYZ T a ξ θ i := by
  simp only [rowYZ, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]

end Weight

/-! ## 3. The a.e. representative of `lamL† x` -/

section Rep
variable (T : Table) (hθ : ∀ c, -Real.pi < LogPolar.boxTh T.bt (T.box c) ∧
  LogPolar.boxTh T.bt (T.box c) + LogPolar.boxB T.bt (T.box c) ≤ Real.pi)

/-- The a.e. representative of `rowSum a` (below): `e^{−2ξ} (y, z)(ξ, θ)` at `ξ + iθ = log z`. -/
def rowRepFn (a : EuclideanSpace ℂ (Fin (nrow T))) (x : Point) : EuclideanSpace ℂ Idx :=
  WithLp.toLp 2 (fun i =>
    ((Real.exp (-(2 * (Stress.lp x).re)) : ℝ) : ℂ) * rowYZ T a (Stress.lp x).re (Stress.lp x).im i)

/-- `Σ_p a_p rowW p`. -/
def rowSum (a : EuclideanSpace ℂ (Fin (nrow T))) : Mass :=
  ∑ p : RowIdx T, a (Fintype.equivFin (RowIdx T) p) • rowW T hθ p

lemma adjoint_lamL_appendL (a b : EuclideanSpace ℂ (Fin (nrow T))) :
    ContinuousLinearMap.adjoint (lamL T hθ) (Parity.appendL _ _ (a, b)) =
      rowSum T hθ a + reflM (rowSum T hθ b) := by
  rw [adjoint_lamL_apply]
  simp only [Parity.appendL, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Fin.append_left,
    Fin.append_right]
  rfl

lemma mem_lp_image_iff {Q : Set (ℝ × ℝ)} (hQ : Q ⊆ LogPolar.strip) {x : Point} (hx : 0 < radius x) :
    x ∈ LogPolar.lp '' Q ↔ lpinv x ∈ Q :=
  ⟨by rintro ⟨q, hq, rfl⟩; rwa [lpinv_lp (hQ hq)], fun h => ⟨_, h, lp_lpinv hx⟩⟩

lemma coeFn_rowW (p : RowIdx T) :
    ⇑(rowW T hθ p) =ᵐ[dx] fun x =>
      WithLp.toLp 2 (fun i => ((Real.exp (-(2 * (lpinv x).1)) * rowWt T p (lpinv x) i : ℝ) : ℂ)) := by
  unfold rowW
  by_cases hk : T.kind p.1 = true
  · rw [if_pos hk]
    have hall : ∀ᵐ x ∂dx, ∀ ix, (((T.cert p.1).Y ix p.2 : ℂ) • cellW T hθ p.1 ix : Mass) x =
        ((T.cert p.1).Y ix p.2 : ℂ) • wtF (LogPolar.boxXi T.bx (T.box p.1)) (LogPolar.boxA T.bx (T.box p.1))
          (LogPolar.boxTh T.bt (T.box p.1)) (LogPolar.boxB T.bt (T.box p.1)) (T.cert p.1).m₁
          (T.cert p.1).m₂ ix x := by
      refine ae_all_iff.2 fun ix => ?_
      filter_upwards [Lp.coeFn_smul ((T.cert p.1).Y ix p.2 : ℂ) (cellW T hθ p.1 ix),
        MemLp.coeFn_toLp (memLp_wtF _ _ _ _ _ _ ix (hθ p.1).1 (hθ p.1).2)] with x h1 h2
      rw [h1, Pi.smul_apply]
      congr 1
    filter_upwards [coeFn_finsetSum Finset.univ
      (fun ix => (((T.cert p.1).Y ix p.2 : ℂ) • cellW T hθ p.1 ix : Mass)), hall,
      ae_restrict_mem VK.isOpen_Ω.measurableSet] with x h1 h2 hx
    rw [h1]
    simp only [h2]
    have hr : 0 < radius x := lt_trans one_pos hx
    have hQs : cellBoxQ T p.1 ⊆ LogPolar.strip := fun q hq =>
      ⟨mem_univ _, by linarith [hq.2.1, (hθ p.1).1], by linarith [hq.2.2, (hθ p.1).2]⟩
    ext i
    simp only [rowWt, if_pos hk, wtF, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hq : lpinv x ∈ cellBoxQ T p.1
    · rw [indicator_of_mem hq]
      simp only [indicator_of_mem ((mem_lp_image_iff hQs hr).2 hq), wtQ, PiLp.toLp_apply]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ix _ => ?_
      ring
    · rw [indicator_of_notMem hq]
      simp only [indicator_of_notMem (mt (mem_lp_image_iff hQs hr).1 hq), PiLp.zero_apply]
      simp
  · rw [if_neg hk]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ Idx) 2 dx] with x hx
    rw [hx]
    ext i
    simp [rowWt, hk]

/-- `lpinv x` is the principal log-polar point `log z` of `z = toC x`. -/
lemma lpinv_eq (x : Point) : lpinv x = ((Stress.lp x).re, (Stress.lp x).im) := by
  have hz : toC x = (⟨x.1, x.2⟩ : ℂ) := Complex.ext (toC_re x) (toC_im x)
  simp only [lpinv, Stress.lp, Complex.log_re, Complex.log_im, hz, radius_eq_norm]

lemma coeFn_rowSum (a : EuclideanSpace ℂ (Fin (nrow T))) :
    ⇑(rowSum T hθ a) =ᵐ[dx] rowRepFn T a := by
  have hall : ∀ᵐ x ∂dx, ∀ p, (a (Fintype.equivFin (RowIdx T) p) • rowW T hθ p : Mass) x =
      a (Fintype.equivFin (RowIdx T) p) •
        WithLp.toLp 2 (fun i => ((Real.exp (-(2 * (lpinv x).1)) * rowWt T p (lpinv x) i : ℝ) : ℂ)) := by
    refine ae_all_iff.2 fun p => ?_
    filter_upwards [Lp.coeFn_smul (a (Fintype.equivFin (RowIdx T) p)) (rowW T hθ p), coeFn_rowW T hθ p]
      with x h1 h2
    rw [h1, Pi.smul_apply, h2]
  filter_upwards [coeFn_finsetSum Finset.univ
    (fun p => (a (Fintype.equivFin (RowIdx T) p) • rowW T hθ p : Mass)), hall] with x h1 h2
  rw [rowSum, h1]
  simp only [h2]
  ext i
  simp only [rowRepFn, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply,
    rowYZ, lpinv_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast
  ring

end Rep

/-! ## 4. The flat field of the rows against the representer -/

section Bridge
open Stress

lemma toC_rYL (x : Point) : toC (rYL x) = conj (toC x) :=
  Complex.ext (by simp [toC_re]) (by simp [toC_im])

lemma lp_rYL {x : Point} (hx2 : x.2 ≠ 0) : Stress.lp (rYL x) = conj (Stress.lp x) := by
  rw [Stress.lp, Stress.lp, toC_rYL, Complex.log_conj]
  intro h
  have := (Complex.arg_eq_pi_iff.1 h).2
  rw [toC_im] at this
  exact hx2 this

lemma inv_toC_eq {x : Point} (hx : x ∈ Ω) : (toC x)⁻¹ = Complex.exp (-Stress.lp x) := by
  rw [Complex.exp_neg, Stress.lp, Complex.exp_log (StreamHyp.toC_ne_zero_of_mem hx)]

lemma inv_toC_re {x : Point} (hx : x ∈ Ω) :
    (toC x)⁻¹.re = Real.exp (-(Stress.lp x).re) * Real.cos (Stress.lp x).im := by
  rw [inv_toC_eq hx, Complex.exp_re, Complex.neg_re, Complex.neg_im, Real.cos_neg]

lemma inv_toC_im {x : Point} (hx : x ∈ Ω) :
    (toC x)⁻¹.im = -(Real.exp (-(Stress.lp x).re) * Real.sin (Stress.lp x).im) := by
  rw [inv_toC_eq hx, Complex.exp_im, Complex.neg_re, Complex.neg_im, Real.sin_neg, mul_neg]

lemma velFnFull_zero (G : Flat) {x : Point} (hx : x ∈ Ω) :
    velFnFull G x 0 = c2 * (((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) *
      (((Real.sin (Stress.lp x).im : ℝ) : ℂ) * G 1 (Stress.lp x).re (Stress.lp x).im +
        ((Real.cos (Stress.lp x).im : ℝ) : ℂ) * G 2 (Stress.lp x).re (Stress.lp x).im)) := by
  simp only [velFnFull, PiLp.toLp_apply, Matrix.cons_val_zero, inv_toC_re hx, inv_toC_im hx]
  push_cast
  ring

lemma velFnFull_one (G : Flat) {x : Point} (hx : x ∈ Ω) :
    velFnFull G x 1 = -c2 * (((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) *
      (((Real.cos (Stress.lp x).im : ℝ) : ℂ) * G 1 (Stress.lp x).re (Stress.lp x).im -
        ((Real.sin (Stress.lp x).im : ℝ) : ℂ) * G 2 (Stress.lp x).re (Stress.lp x).im)) := by
  simp only [velFnFull, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, inv_toC_re hx,
    inv_toC_im hx]
  push_cast
  ring

lemma lp_im_pos {x : Point} (h : 0 < x.2) : 0 < (Stress.lp x).im := by
  have h1 : 0 ≤ (Stress.lp x).im := by
    simp only [Stress.lp, Complex.log_im]; exact Complex.arg_nonneg_iff.2 (by rw [toC_im]; exact h.le)
  have h2 := (lp_im_bounds h.ne').1
  rwa [abs_of_nonneg h1] at h2

lemma lp_im_neg {x : Point} (h : x.2 < 0) : (Stress.lp x).im < 0 := by
  simp only [Stress.lp, Complex.log_im]; exact Complex.arg_neg_iff.2 (by rw [toC_im]; exact h)

variable (T : Table) (κ : ℝ)

lemma exp_two (ξ : ℝ) : ((Real.exp (-(2 * ξ)) : ℝ) : ℂ) =
    ((Real.exp (-ξ) : ℝ) : ℂ) * ((Real.exp (-ξ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring

lemma sin_cos_one (θ : ℝ) : ((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ) +
    ((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) = 1 := by
  have h : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by
    rw [← Real.sin_sq_add_cos_sq θ]; ring
  exact_mod_cast h

/-- Pointwise identity, even extension, off the axis. -/
lemma vel_even_pt (hup : ∀ c, 0 ≤ LogPolar.boxTh T.bt (T.box c)) (a : EuclideanSpace ℂ (Fin (nrow T)))
    {x : Point} (hx : x ∈ Ω) (hx2 : x.2 ≠ 0) :
    velFnFull (flatEvenExt (rowFlat T κ a)) x = (-c2) • (kInv κ • (rowRepFn T a x +
      WithLp.toLp 2 (fun i => ySgn i * rowRepFn T (-a) (rYL x) i))) := by
  have hr : Stress.lp (rYL x) = conj (Stress.lp x) := lp_rYL hx2
  have hE := exp_two (Stress.lp x).re
  have hsc := sin_cos_one (Stress.lp x).im
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [velFnFull_zero _ hx]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.toLp_apply, rowRepFn, hr, Complex.conj_re,
      Complex.conj_im, smul_eq_mul, flatEvenExt, rowFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ySgn_zero, hE]
    rcases lt_or_gt_of_ne hx2 with hneg | hpos
    · have hθ := lp_im_neg hneg
      rw [abs_of_neg hθ, show sgnR (Stress.lp x).im = -1 by simp [sgnR, hθ],
        rowYZ_neg_arg T hup a hθ, rowYZ_neg, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg]
      linear_combination (c2 * kInv κ * ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) *
        ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) * rowYZ T a (Stress.lp x).re (-(Stress.lp x).im) 0) * hsc
    · have hθ := lp_im_pos hpos
      rw [abs_of_pos hθ, show sgnR (Stress.lp x).im = 1 by simp [sgnR, hθ.le],
        rowYZ_neg_arg T hup (-a) (neg_neg_of_pos hθ)]
      linear_combination (-c2 * kInv κ * ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) *
        ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) * rowYZ T a (Stress.lp x).re (Stress.lp x).im 0) * hsc
  · simp only [Fin.mk_one, Fin.isValue]
    rw [velFnFull_one _ hx]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.toLp_apply, rowRepFn, hr, Complex.conj_re,
      Complex.conj_im, smul_eq_mul, flatEvenExt, rowFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ySgn_one, hE]
    rcases lt_or_gt_of_ne hx2 with hneg | hpos
    · have hθ := lp_im_neg hneg
      rw [abs_of_neg hθ, show sgnR (Stress.lp x).im = -1 by simp [sgnR, hθ],
        rowYZ_neg_arg T hup a hθ, rowYZ_neg, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg]
      linear_combination (-c2 * kInv κ * ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) *
        ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) * rowYZ T a (Stress.lp x).re (-(Stress.lp x).im) 1) * hsc
    · have hθ := lp_im_pos hpos
      rw [abs_of_pos hθ, show sgnR (Stress.lp x).im = 1 by simp [sgnR, hθ.le],
        rowYZ_neg_arg T hup (-a) (neg_neg_of_pos hθ)]
      linear_combination (-c2 * kInv κ * ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) *
        ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) * rowYZ T a (Stress.lp x).re (Stress.lp x).im 1) * hsc

/-- Pointwise identity, odd extension, off the axis. -/
lemma vel_odd_pt (hup : ∀ c, 0 ≤ LogPolar.boxTh T.bt (T.box c)) (a : EuclideanSpace ℂ (Fin (nrow T)))
    {x : Point} (hx : x ∈ Ω) (hx2 : x.2 ≠ 0) :
    velFnFull (flatOddExt (rowFlat T κ a)) x = (-c2) • (kInv κ • (rowRepFn T a x +
      WithLp.toLp 2 (fun i => ySgn i * rowRepFn T a (rYL x) i))) := by
  have hr : Stress.lp (rYL x) = conj (Stress.lp x) := lp_rYL hx2
  have hE := exp_two (Stress.lp x).re
  have hsc := sin_cos_one (Stress.lp x).im
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [velFnFull_zero _ hx]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.toLp_apply, rowRepFn, hr, Complex.conj_re,
      Complex.conj_im, smul_eq_mul, flatOddExt, rowFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ySgn_zero, hE]
    rcases lt_or_gt_of_ne hx2 with hneg | hpos
    · have hθ := lp_im_neg hneg
      rw [abs_of_neg hθ, show sgnR (Stress.lp x).im = -1 by simp [sgnR, hθ],
        rowYZ_neg_arg T hup a hθ, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg]
      linear_combination (-c2 * kInv κ * ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) *
        ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) * rowYZ T a (Stress.lp x).re (-(Stress.lp x).im) 0) * hsc
    · have hθ := lp_im_pos hpos
      rw [abs_of_pos hθ, show sgnR (Stress.lp x).im = 1 by simp [sgnR, hθ.le],
        rowYZ_neg_arg T hup a (neg_neg_of_pos hθ)]
      linear_combination (-c2 * kInv κ * ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) *
        ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) * rowYZ T a (Stress.lp x).re (Stress.lp x).im 0) * hsc
  · simp only [Fin.mk_one, Fin.isValue]
    rw [velFnFull_one _ hx]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.toLp_apply, rowRepFn, hr, Complex.conj_re,
      Complex.conj_im, smul_eq_mul, flatOddExt, rowFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ySgn_one, hE]
    rcases lt_or_gt_of_ne hx2 with hneg | hpos
    · have hθ := lp_im_neg hneg
      rw [abs_of_neg hθ, show sgnR (Stress.lp x).im = -1 by simp [sgnR, hθ],
        rowYZ_neg_arg T hup a hθ, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg]
      linear_combination (c2 * kInv κ * ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) *
        ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) * rowYZ T a (Stress.lp x).re (-(Stress.lp x).im) 1) * hsc
    · have hθ := lp_im_pos hpos
      rw [abs_of_pos hθ, show sgnR (Stress.lp x).im = 1 by simp [sgnR, hθ.le],
        rowYZ_neg_arg T hup a (neg_neg_of_pos hθ)]
      linear_combination (-c2 * kInv κ * ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) *
        ((Real.exp (-(Stress.lp x).re) : ℝ) : ℂ) * rowYZ T a (Stress.lp x).re (Stress.lp x).im 1) * hsc

variable (hθ : ∀ c, -Real.pi < LogPolar.boxTh T.bt (T.box c) ∧
  LogPolar.boxTh T.bt (T.box c) + LogPolar.boxB T.bt (T.box c) ≤ Real.pi) [Fact (0 < κ)]

omit [Fact (0 < κ)] in
lemma coeFn_repMass (a b : EuclideanSpace ℂ (Fin (nrow T))) :
    ⇑((-c2) • (kInv κ • (rowSum T hθ a + reflM (rowSum T hθ b))) : Mass) =ᵐ[dx]
      fun x => (-c2) • (kInv κ • (rowRepFn T a x +
        WithLp.toLp 2 (fun i => ySgn i * rowRepFn T b (rYL x) i))) := by
  filter_upwards [Lp.coeFn_smul (-c2) (kInv κ • (rowSum T hθ a + reflM (rowSum T hθ b))),
    Lp.coeFn_smul (kInv κ) (rowSum T hθ a + reflM (rowSum T hθ b)),
    Lp.coeFn_add (rowSum T hθ a) (reflM (rowSum T hθ b)), coeFn_rowSum T hθ a,
    coeFn_reflM (rowSum T hθ b), ae_comp_rYL (coeFn_rowSum T hθ b)] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.smul_apply, h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5]
  simp only [h6]

omit [Fact (0 < κ)] in
lemma curlFnFull_rowFlat_even (a : EuclideanSpace ℂ (Fin (nrow T))) :
    curlFnFull (flatEvenExt (rowFlat T κ a)) = 0 :=
  funext fun x => by simp [curlFnFull, flatEvenExt, rowFlat]

omit [Fact (0 < κ)] in
lemma curlFnFull_rowFlat_odd (a : EuclideanSpace ℂ (Fin (nrow T))) :
    curlFnFull (flatOddExt (rowFlat T κ a)) = 0 :=
  funext fun x => by simp [curlFnFull, flatOddExt, rowFlat]

/-- From the two slots to the element of `Feature`. -/
lemma full_eq_of {G : Flat} (hc : curlFnFull G = 0) (M : Mass) (hv : velFnFull G =ᵐ[dx] ⇑M) :
    flatFeatureFull G = WithLp.toLp 2 ((0 : CurlL2), M) := by
  have m1 : MemLp (curlFnFull G) 2 dx := by rw [hc]; exact MemLp.zero
  have m2 : MemLp (velFnFull G) 2 dx := (Lp.memLp M).ae_eq hv.symm
  rw [flatFeatureFull_of ⟨m1, m2⟩]
  congr 1
  refine Prod.ext ?_ ?_
  · exact Lp.ext ((MemLp.coeFn_toLp m1).trans (by rw [hc]; exact (Lp.coeFn_zero _ _ _).symm))
  · exact Lp.ext ((MemLp.coeFn_toLp m2).trans hv)

omit [Fact (0 < κ)] in
/-- **The bridge, even sector.** Under `0 ≤ θ₀` for every cell (all cells in the closed upper half strip),
the flat feature of the program's row slots is `−2^{-1/2}` times the representer of the row vector
`(a, −a)`: `flatFeature (rowFlat a) = −c₂ • rowRep (a, −a)`, `c₂ = 2^{-1/2}`. -/
theorem flatFeature_rowFlat (hup : ∀ c, 0 ≤ LogPolar.boxTh T.bt (T.box c))
    (a : EuclideanSpace ℂ (Fin (nrow T))) :
    flatFeature (rowFlat T κ a) = (-c2) • rowRep T hθ κ (Parity.appendL _ _ (a, -a)) := by
  have hv : velFnFull (flatEvenExt (rowFlat T κ a)) =ᵐ[dx]
      ⇑((-c2) • (kInv κ • (rowSum T hθ a + reflM (rowSum T hθ (-a)))) : Mass) := by
    filter_upwards [coeFn_repMass T κ hθ a (-a), ae_restrict_mem VK.isOpen_Ω.measurableSet,
      ae_restrict_of_ae ae_ne_axis] with x h hx hx2
    rw [h]
    exact vel_even_pt T κ hup a hx hx2
  rw [flatFeature_eq_full, full_eq_of (curlFnFull_rowFlat_even T κ a) _ hv, rowRep,
    adjoint_lamL_appendL, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  rfl

omit [Fact (0 < κ)] in
/-- **The bridge, odd sector.** `flatFeatureO (rowFlat a) = −c₂ • rowRep (a, a)`. -/
theorem flatFeatureO_rowFlat (hup : ∀ c, 0 ≤ LogPolar.boxTh T.bt (T.box c))
    (a : EuclideanSpace ℂ (Fin (nrow T))) :
    flatFeatureO (rowFlat T κ a) = (-c2) • rowRep T hθ κ (Parity.appendL _ _ (a, a)) := by
  have hv : velFnFull (flatOddExt (rowFlat T κ a)) =ᵐ[dx]
      ⇑((-c2) • (kInv κ • (rowSum T hθ a + reflM (rowSum T hθ a))) : Mass) := by
    filter_upwards [coeFn_repMass T κ hθ a a, ae_restrict_mem VK.isOpen_Ω.measurableSet,
      ae_restrict_of_ae ae_ne_axis] with x h hx hx2
    rw [h]
    exact vel_odd_pt T κ hup a hx hx2
  rw [flatFeatureO, full_eq_of (curlFnFull_rowFlat_odd T κ a) _ hv, rowRep,
    adjoint_lamL_appendL, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  rfl

end Bridge

end LowCells

/-! ## 5. The norm of a flat feature as a half-strip integral -/

namespace Stress
open MeasureTheory Set Filter
open scoped ComplexConjugate

/-- `Σ_s conj F_s G_s` at `(Re w, Im w)`, no reflection. -/
def fullDensity (F G : Flat) (w : ℂ) : ℂ :=
  conj (F 0 w.re w.im) * G 0 w.re w.im + conj (F 1 w.re w.im) * G 1 w.re w.im +
    conj (F 2 w.re w.im) * G 2 w.re w.im

lemma pair_alg1 (c R A B N X Y P1 P2 Q1 Q2 : ℂ) (hc : conj c * c = 1 / 2)
    (hR : conj R = R) (hA : conj A = A) (hB : conj B = B) (hRR : R * R = N) (hAB : A * A + B * B = N) :
    conj (-c * R * X) * (-c * R * Y) +
      (conj (c * (-B * P1 + A * P2)) * (c * (-B * Q1 + A * Q2)) +
        conj (-c * (A * P1 + B * P2)) * (-c * (A * Q1 + B * Q2))) =
      (1 / 2 : ℂ) * (N * (conj X * Y + conj P1 * Q1 + conj P2 * Q2)) := by
  have := pair_alg c 1 R A B N X Y P1 P2 Q1 Q2 hc (by simp) hR hA hB hRR hAB
  simpa only [one_mul] using this

lemma pair_pt_full (F G : Flat) (x : Point) :
    inner ℂ (curlFnFull F x) (curlFnFull G x) + inner ℂ (velFnFull F x) (velFnFull G x) =
      (1 / 2 : ℂ) * ((Complex.normSq (toC x) : ℂ)⁻¹ * fullDensity F G (lp x)) := by
  have hRR : ((‖toC x‖⁻¹ : ℝ) : ℂ) * ((‖toC x‖⁻¹ : ℝ) : ℂ) = (Complex.normSq (toC x) : ℂ)⁻¹ := by
    rw [Complex.normSq_eq_norm_sq]; push_cast; ring
  have hAB : (((toC x)⁻¹.re : ℝ) : ℂ) * (((toC x)⁻¹.re : ℝ) : ℂ) +
      (((toC x)⁻¹.im : ℝ) : ℂ) * (((toC x)⁻¹.im : ℝ) : ℂ) = (Complex.normSq (toC x) : ℂ)⁻¹ := by
    have hr : (toC x)⁻¹.re * (toC x)⁻¹.re + (toC x)⁻¹.im * (toC x)⁻¹.im =
        (Complex.normSq (toC x))⁻¹ := by
      rw [← Complex.normSq_inv, Complex.normSq_apply]
    exact_mod_cast hr
  simp only [RCLike.inner_apply', PiLp.inner_apply, Fin.sum_univ_two, curlFnFull, velFnFull,
    Matrix.cons_val_zero, Matrix.cons_val_one, fullDensity]
  exact pair_alg1 _ _ _ _ _ _ _ _ _ _ _ conj_inv_sqrt_two_mul (Complex.conj_ofReal _)
    (Complex.conj_ofReal _) (Complex.conj_ofReal _) hRR hAB

/-- **The inner product of two full-strip flat features**:
`⟪flatFeatureFull F, flatFeatureFull G⟫ = ½ ∫_{0<ξ, −π<θ<π} Σ_s conj F_s G_s (ξ, θ)`. -/
theorem inner_flatFeatureFull (F G : Flat) (hF : FL2Full F) (hG : FL2Full G) :
    inner ℂ (flatFeatureFull F) (flatFeatureFull G) =
      (1 / 2 : ℂ) * ∫ w in halfStrip, fullDensity F G w := by
  rw [flatFeatureFull_of hF, flatFeatureFull_of hG]
  simp only [WithLp.prod_inner_apply]
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  have hae : ∀ᵐ x ∂dx, inner ℂ (hF.1.toLp _ x) (hG.1.toLp _ x) + inner ℂ (hF.2.toLp _ x) (hG.2.toLp _ x) =
      (1 / 2 : ℂ) * ((Complex.normSq (toC x) : ℂ)⁻¹ * fullDensity F G (lp x)) := by
    filter_upwards [MemLp.coeFn_toLp hF.1, MemLp.coeFn_toLp hG.1, MemLp.coeFn_toLp hF.2,
      MemLp.coeFn_toLp hG.2] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    exact pair_pt_full F G x
  rw [integral_congr_ae hae, integral_dx_eq_halfStrip, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_halfStrip fun w hw => ?_
  have hn : (Complex.normSq (Complex.exp w) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Complex.normSq_pos.2 (Complex.exp_ne_zero w)).ne'
  simp only [lp, toC.apply_symm_apply, Complex.log_exp hw.2.1 hw.2.2.le, Complex.real_smul]
  field_simp

/-- The open upper half strip `(0, ∞) × (0, π)`. -/
abbrev upperQ : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 Real.pi

/-- **Folding the half strip**: for `f` invariant under `w ↦ w̄`,
`∫_{0<ξ, −π<θ<π} f = 2 ∫_{(0,∞)×(0,π)} f(ξ + iθ) dξ dθ` (both sides `0` when `f` is not integrable). -/
lemma integral_halfStrip_fold (f : ℂ → ℂ) (hf : ∀ w, f (conj w) = f w) :
    ∫ w in halfStrip, f w = 2 * ∫ q in upperQ, f ⟨q.1, q.2⟩ := by
  set g : ℝ × ℝ → ℂ := fun q => f ⟨q.1, q.2⟩ with hg
  have e0 : ∫ w in halfStrip, f w = ∫ q in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, g q := by
    have h := (Complex.volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) f halfStrip
    have hs : Complex.measurableEquivRealProd.symm ⁻¹' halfStrip = Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi := by
      ext q; simp [halfStrip]
    rw [hs] at h
    rw [← h]
    rfl
  have hgr : ∀ q, g (VK.rYL q) = g q := fun q => by
    simp only [hg, VK.rYL_apply]
    have e : (⟨q.1, -q.2⟩ : ℂ) = conj ⟨q.1, q.2⟩ := Complex.ext (by simp) (by simp)
    rw [e, hf]
  set L : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-Real.pi) 0 with hL
  have hLU : VK.rYL ⁻¹' upperQ = L := by
    ext q; simp only [mem_preimage, VK.rYL_apply, mem_prod, mem_Ioi, mem_Ioo, hL]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  have hmU : MeasurableSet upperQ := measurableSet_Ioi.prod measurableSet_Ioo
  have hmL : MeasurableSet L := measurableSet_Ioi.prod measurableSet_Ioo
  have hdisj : Disjoint upperQ L := by
    rw [Set.disjoint_left]
    rintro q ⟨-, h1, -⟩ ⟨-, -, h2⟩
    linarith
  have hae : (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume] (upperQ ∪ L : Set (ℝ × ℝ)) := by
    filter_upwards [ae_ne_axis] with q hq
    refine propext ?_
    change q ∈ (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) ↔ q ∈ (upperQ ∪ L : Set (ℝ × ℝ))
    simp only [mem_union, mem_prod, mem_Ioi, mem_Ioo, hL]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases lt_or_gt_of_ne hq with h | h
      · exact Or.inr ⟨h1, h2, h⟩
      · exact Or.inl ⟨h1, h, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by linarith [Real.pi_pos], h3⟩
      · exact ⟨h1, h2, by linarith [Real.pi_pos]⟩
  have eL : ∫ q in L, g q = ∫ q in upperQ, g q := by
    have h := VK.mp_rYL.setIntegral_preimage_emb VK.memb_rYL g upperQ
    rw [hLU] at h
    rw [← h]
    exact setIntegral_congr_fun hmL fun q _ => (hgr q).symm
  rw [e0, setIntegral_congr_set hae]
  by_cases hi : IntegrableOn g upperQ
  · have hiL : IntegrableOn g L := by
      have h := (VK.mp_rYL.integrableOn_comp_preimage VK.memb_rYL (f := g) (s := upperQ)).2 hi
      rw [hLU] at h
      refine h.congr_fun (fun q _ => hgr q) hmL
    rw [setIntegral_union hdisj hmL hi hiL, eL]
    ring
  · have hU : ∫ q in upperQ, g q = 0 := integral_undef hi
    have hS : ¬ IntegrableOn g (upperQ ∪ L) := fun h => hi (h.mono_set subset_union_left)
    rw [integral_undef hS, hU, mul_zero]

lemma norm_full_of_density {G F : Flat} (hG : FL2Full G)
    (hd : ∀ w, fullDensity G G w = ∑ s : Fin 3, ((‖F s w.re |w.im|‖ ^ 2 : ℝ) : ℂ)) :
    ‖flatFeatureFull G‖ ^ 2 = ∫ q in upperQ, ∑ s : Fin 3, ‖F s q.1 q.2‖ ^ 2 := by
  have h := inner_flatFeatureFull G G hG hG
  simp_rw [hd] at h
  rw [integral_halfStrip_fold _ (fun w => by simp [abs_neg])] at h
  have hU : ∫ q in upperQ, ∑ s : Fin 3, ((‖F s (⟨q.1, q.2⟩ : ℂ).re |(⟨q.1, q.2⟩ : ℂ).im|‖ ^ 2 : ℝ) : ℂ) =
      ∫ q in upperQ, ((∑ s : Fin 3, ‖F s q.1 q.2‖ ^ 2 : ℝ) : ℂ) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
    simp only [abs_of_pos hq.2.1]
    push_cast
    rfl
  rw [hU, integral_complex_ofReal] at h
  have e : (1 / 2 : ℂ) * (2 * ((∫ q in upperQ, ∑ s : Fin 3, ‖F s q.1 q.2‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ q in upperQ, ∑ s : Fin 3, ‖F s q.1 q.2‖ ^ 2 : ℝ) : ℂ) := by ring
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h, e, RCLike.re_to_complex, Complex.ofReal_re]

lemma norm_sgnR (θ : ℝ) : ‖sgnR θ‖ = 1 := by
  unfold sgnR; split_ifs <;> simp

/-- **The norm of `flatFeature` as a half-strip integral**: for `FL2 F`,
`‖flatFeature F‖² = ∫_{(0,∞)×(0,π)} Σ_s |F_s(ξ, θ)|² dξ dθ`. -/
theorem norm_flatFeature_half (F : Flat) (hF : FL2 F) :
    ‖flatFeature F‖ ^ 2 = ∫ q in upperQ, ∑ s : Fin 3, ‖F s q.1 q.2‖ ^ 2 := by
  rw [flatFeature_eq_full]
  refine norm_full_of_density ((fl2_iff_full F).1 hF) fun w => ?_
  simp only [fullDensity, flatEvenExt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three, Complex.conj_mul', norm_mul, norm_sgnR, one_mul]
  push_cast; rfl

/-- **The norm of `flatFeatureO` as a half-strip integral**: for `FL2Full (flatOddExt F)`,
`‖flatFeatureO F‖² = ∫_{(0,∞)×(0,π)} Σ_s |F_s(ξ, θ)|² dξ dθ`. -/
theorem norm_flatFeatureO_half (F : Flat) (hF : FL2Full (flatOddExt F)) :
    ‖flatFeatureO F‖ ^ 2 = ∫ q in upperQ, ∑ s : Fin 3, ‖F s q.1 q.2‖ ^ 2 := by
  rw [flatFeatureO]
  refine norm_full_of_density hF fun w => ?_
  simp only [fullDensity, flatOddExt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three, Complex.conj_mul', norm_mul, norm_sgnR, one_mul]
  push_cast; rfl

end Stress
end Karman.Wake

#print axioms Karman.Wake.LowCells.rowFlat_slots
#print axioms Karman.Wake.LowCells.flatFeature_rowFlat
#print axioms Karman.Wake.LowCells.flatFeatureO_rowFlat
#print axioms Karman.Wake.Stress.inner_flatFeatureFull
#print axioms Karman.Wake.Stress.norm_flatFeature_half
#print axioms Karman.Wake.Stress.norm_flatFeatureO_half
