import Karman.HQGeneral

/-! # The centre operator on a stream field: the full-strip stream triple, gradient and mass

Part 1 of `notes/lean/factorisation/stream-briefs.md`, Module A (the main statements are in
`SepCentreRep.lean`). Everything here holds for an arbitrary `StreamHyp` stream Ψ at any κ > 0.

* Odd streams (Ψ(w̄) = −Ψ(w)): `dξ_conj_odd`, `dθ_conj_odd`, `lapLP_conj_odd` (the even versions are in
  `StreamNorm`).
* `streamFull κ Ψ = (e^{−ξ}ΔΨ, √κ Ψ_ξ, √κ Ψ_θ)` read on the FULL strip at `ξ + iθ`, no reflection.
  `em_streamField_full`: `em (streamField Ψ) = flatFeatureFull (streamFull κ Ψ)`, NO parity hypothesis.
  `evenExt_streamFlat`, `oddExt_streamFlat`: the even (odd) extension of the half-strip triple `streamFlat` is
  `streamFull` when Ψ is even (odd); hence `em_streamField_odd` (and `em_streamField` again).
* If `em v = flatFeatureFull F` (F square integrable): `inner_em_curlHalf`:
  ⟪em u, flatFeatureFull (F₀, 0, 0)⟫ = ⟪u, 𝒦 v⟫; `inner_em_velHalf`: ⟪em u, flatFeatureFull (0, F₁, F₂)⟫ = κ⟪u, 𝒩 v⟫.
-/

noncomputable section
namespace Karman.Wake
namespace SepRep
open MeasureTheory Set Filter
open Karman.Wake.Stress
open scoped ComplexConjugate Real

/-! ## 1. Odd streams -/

section Odd
variable {Ψ : ℂ → ℂ} (hΨ : ∀ w, Ψ (conj w) = -Ψ w)
include hΨ

lemma fderiv_conj_odd (w : ℂ) :
    fderiv ℝ Ψ w = -((fderiv ℝ Ψ (conj w)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) := by
  have e : Ψ = -(Ψ ∘ Complex.conjCLE) := funext fun v => by simp [hΨ]
  conv_lhs => rw [e]
  rw [fderiv_neg, Complex.conjCLE.comp_right_fderiv, Complex.conjCLE_apply]

lemma fderiv2_conj_odd (w a u : ℂ) :
    fderiv ℝ (fderiv ℝ Ψ) w a u = -fderiv ℝ (fderiv ℝ Ψ) (conj w) (conj a) (conj u) := by
  let Φ : (ℂ →L[ℝ] ℂ) ≃L[ℝ] (ℂ →L[ℝ] ℂ) :=
    (ContinuousLinearEquiv.arrowCongr Complex.conjCLE.symm (ContinuousLinearEquiv.refl ℝ ℂ)).trans
      (ContinuousLinearEquiv.neg ℝ)
  have hΦ : ∀ L : ℂ →L[ℝ] ℂ, Φ L = -(L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) := fun L =>
    ContinuousLinearMap.ext fun v => by simp [Φ]
  have e : fderiv ℝ Ψ = Φ ∘ (fderiv ℝ Ψ ∘ Complex.conjCLE) := funext fun v => by
    simp only [Function.comp_apply, hΦ, Complex.conjCLE_apply]
    exact fderiv_conj_odd hΨ v
  rw [show fderiv ℝ (fderiv ℝ Ψ) w = fderiv ℝ (Φ ∘ (fderiv ℝ Ψ ∘ Complex.conjCLE)) w from
    congrArg (fun f => fderiv ℝ f w) e, Φ.comp_fderiv, Complex.conjCLE.comp_right_fderiv]
  simp [hΦ]

lemma lapLP_conj_odd (w : ℂ) : lapLP Ψ (conj w) = -lapLP Ψ w := by
  simp only [lapLP]
  rw [fderiv2_conj_odd hΨ w 1 1, fderiv2_conj_odd hΨ w Complex.I Complex.I]
  simp
  ring

lemma dξ_conj_odd (w : ℂ) : dξ Ψ (conj w) = -dξ Ψ w := by
  simp only [dξ]
  rw [fderiv_conj_odd hΨ w]
  simp

lemma dθ_conj_odd (w : ℂ) : dθ Ψ (conj w) = dθ Ψ w := by
  simp only [dθ]
  rw [fderiv_conj_odd hΨ w]
  simp

end Odd

/-! ## 2. Reading a half-strip value at `(ξ, |θ|)` -/

lemma pt_abs_of_neg {ξ θ : ℝ} (h : θ < 0) : pt ξ |θ| = conj (pt ξ θ) := by
  rw [abs_of_neg h, pt_conj]

/-- A function with `f(w̄) = s f(w)` read at the reflected point. -/
lemma at_abs {f : ℂ → ℂ} {s : ℂ} (hf : ∀ w, f (conj w) = s * f w) (ξ θ : ℝ) :
    f (pt ξ |θ|) = (if θ < 0 then s else 1) * f (pt ξ θ) := by
  rcases lt_or_ge θ 0 with h | h
  · rw [if_pos h, pt_abs_of_neg h, hf]
  · rw [if_neg (not_lt.2 h), abs_of_nonneg h, one_mul]

lemma sgnR_def (θ : ℝ) : sgnR θ = if θ < 0 then -1 else 1 := rfl

/-! ## 3. The full-strip stream triple -/

/-- `(e^{−ξ}ΔΨ, √κ Ψ_ξ, √κ Ψ_θ)` at `ξ + iθ`, on the full strip (no reflection). -/
def streamFull (κ : ℝ) (Ψ : ℂ → ℂ) : Flat := ![
  fun ξ θ => ((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ (pt ξ θ),
  fun ξ θ => ((Real.sqrt κ : ℝ) : ℂ) * dξ Ψ (pt ξ θ),
  fun ξ θ => ((Real.sqrt κ : ℝ) : ℂ) * dθ Ψ (pt ξ θ)]

/-- Even streams: the even extension of `streamFlat` is `streamFull`. -/
theorem evenExt_streamFlat {Ψ : ℂ → ℂ} (he : ∀ w, Ψ (conj w) = Ψ w) (κ : ℝ) :
    flatEvenExt (streamFlat κ Ψ) = streamFull κ Ψ := by
  have hl : ∀ w, lapLP Ψ (conj w) = 1 * lapLP Ψ w := fun w => by rw [lapLP_conj he, one_mul]
  have hx : ∀ w, dξ Ψ (conj w) = 1 * dξ Ψ w := fun w => by rw [dξ_conj he, one_mul]
  have ht : ∀ w, dθ Ψ (conj w) = (-1) * dθ Ψ w := fun w => by rw [dθ_conj he]; ring
  funext s ξ θ
  fin_cases s
  · show ((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ (pt ξ |θ|) = ((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ (pt ξ θ)
    rw [at_abs hl, ite_self, one_mul]
  · show ((Real.sqrt κ : ℝ) : ℂ) * dξ Ψ (pt ξ |θ|) = ((Real.sqrt κ : ℝ) : ℂ) * dξ Ψ (pt ξ θ)
    rw [at_abs hx, ite_self, one_mul]
  · show sgnR θ * (((Real.sqrt κ : ℝ) : ℂ) * dθ Ψ (pt ξ |θ|)) =
      ((Real.sqrt κ : ℝ) : ℂ) * dθ Ψ (pt ξ θ)
    rw [at_abs ht, sgnR_def]
    split_ifs <;> ring

/-- Odd streams: the odd extension of `streamFlat` is `streamFull`. -/
theorem oddExt_streamFlat {Ψ : ℂ → ℂ} (ho : ∀ w, Ψ (conj w) = -Ψ w) (κ : ℝ) :
    flatOddExt (streamFlat κ Ψ) = streamFull κ Ψ := by
  have hl : ∀ w, lapLP Ψ (conj w) = (-1) * lapLP Ψ w := fun w => by rw [lapLP_conj_odd ho]; ring
  have hx : ∀ w, dξ Ψ (conj w) = (-1) * dξ Ψ w := fun w => by rw [dξ_conj_odd ho]; ring
  have ht : ∀ w, dθ Ψ (conj w) = 1 * dθ Ψ w := fun w => by rw [dθ_conj_odd ho, one_mul]
  funext s ξ θ
  fin_cases s
  · show sgnR θ * (((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ (pt ξ |θ|)) =
      ((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ (pt ξ θ)
    rw [at_abs hl, sgnR_def]
    split_ifs <;> ring
  · show sgnR θ * (((Real.sqrt κ : ℝ) : ℂ) * dξ Ψ (pt ξ |θ|)) =
      ((Real.sqrt κ : ℝ) : ℂ) * dξ Ψ (pt ξ θ)
    rw [at_abs hx, sgnR_def]
    split_ifs <;> ring
  · show ((Real.sqrt κ : ℝ) : ℂ) * dθ Ψ (pt ξ |θ|) = ((Real.sqrt κ : ℝ) : ℂ) * dθ Ψ (pt ξ θ)
    rw [at_abs ht, ite_self, one_mul]

lemma pt_lp (x : Point) : pt (lp x).re (lp x).im = lp x := pt_log (toC x)

/-- Pointwise curl slot (no parity). -/
lemma curl_pt_full (Ψ : ℂ → ℂ) (κ : ℝ) {x : Point} (hx : x ∈ Ω) :
    -c2 * ((Complex.normSq (toC x) : ℂ)⁻¹ * lapLP Ψ (lp x)) = curlFnFull (streamFull κ Ψ) x := by
  have h1 := norm_inv_exp_re hx
  have h2 : ((‖toC x‖⁻¹ : ℝ) : ℂ) * ((Real.exp (-(lp x).re) : ℝ) : ℂ) =
      (Complex.normSq (toC x) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, h1, Complex.ofReal_inv]
  show _ = -c2 * ((‖toC x‖⁻¹ : ℝ) : ℂ) *
    (((Real.exp (-(lp x).re) : ℝ) : ℂ) * lapLP Ψ (pt (lp x).re (lp x).im))
  rw [pt_lp, ← h2]
  ring

/-- Pointwise velocity slots (no parity). -/
lemma vel_pt_full {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) (κ : ℝ) {x : Point}
    (hx : x ∈ Ω) :
    ((Real.sqrt κ : ℝ) : ℂ) • VK.vec (curlOf c2 (liftStream Ψ c₀)) x = velFnFull (streamFull κ Ψ) x := by
  have hz := StreamHyp.toC_ne_zero_of_mem hx
  obtain ⟨e0, e1⟩ := h.curlOf_liftStream_apply c2 hz (Complex.exp_log hz)
  have hp := pt_lp x
  ext k
  fin_cases k
  · simp only [velFnFull, streamFull, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, VK.vec_apply,
      PiLp.toLp_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
    rw [hp, e0, ← Stress.lp]
    ring
  · simp only [velFnFull, streamFull, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, VK.vec_apply,
      PiLp.toLp_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
    rw [hp, e1, ← Stress.lp]
    ring

section Stream
variable {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) (κ : ℝ) [Fact (0 < κ)]
include h

/-- The two representatives of `em (streamField Ψ)` are those of `streamFull κ Ψ`. -/
lemma streamFull_ae :
    (VK.curlMap κ (VK.toVκ κ (streamField Ψ c₀ ξL h κ)) : Point → ℂ) =ᵐ[dx]
        curlFnFull (streamFull κ Ψ) ∧
      ((((Real.sqrt κ : ℝ) : ℂ) • VK.ι κ (VK.toVκ κ (streamField Ψ c₀ ξL h κ)) : VK.Mass) :
        Point → EuclideanSpace ℂ Idx) =ᵐ[dx] velFnFull (streamFull κ Ψ) := by
  set v := streamField Ψ c₀ ξL h κ
  have hc : VK.curlMap κ (VK.toVκ κ v) = VK.curlL.compLpL 2 dx (VK.γ₀ₗ κ v) := by
    simp only [VK.curlMap, ContinuousLinearMap.comp_apply, VK.γ_toVκ, VK.γ₀_apply]
  constructor
  · rw [hc]
    filter_upwards [VK.curlL.coeFn_compLpL (VK.γ₀ₗ κ v), VK.coeFn_γ₀ₗ κ v,
      StreamHyp.ae_curlAt_liftStream h c2, ae_restrict_mem VK.isOpen_Ω.measurableSet]
      with x hx1 hx2 hx3 hx
    rw [hx1, hx2, VK.curlL_gvec, streamField_val]
    rw [show ((Real.sqrt 2 : ℂ))⁻¹ = c2 from rfl, hx3]
    exact curl_pt_full Ψ κ hx
  · rw [VK.ι_toVκ, VK.ι₀_apply]
    filter_upwards [Lp.coeFn_smul (((Real.sqrt κ : ℝ) : ℂ)) (VK.ι₀ₗ κ v), VK.coeFn_ι₀ₗ κ v,
      ae_restrict_mem VK.isOpen_Ω.measurableSet] with x hx1 hx2 hx
    rw [hx1, Pi.smul_apply, hx2, streamField_val]
    exact vel_pt_full h κ hx

theorem fl2_streamFull : FL2Full (streamFull κ Ψ) :=
  ⟨(Lp.memLp _).ae_eq (streamFull_ae h κ).1, (Lp.memLp _).ae_eq (streamFull_ae h κ).2⟩

/-- **`em` of a stream field is the full-strip flat feature of its stream triple** (no parity). -/
theorem em_streamField_full :
    VK.em κ (VK.toVκ κ (streamField Ψ c₀ ξL h κ)) = flatFeatureFull (streamFull κ Ψ) := by
  obtain ⟨h1, h2⟩ := streamFull_ae h κ
  have m := fl2_streamFull h κ
  rw [flatFeatureFull_of m, VK.em_apply]
  congr 1
  exact Prod.ext (Lp.ext (h1.trans (MemLp.coeFn_toLp m.1).symm))
    (Lp.ext (h2.trans (MemLp.coeFn_toLp m.2).symm))

/-- **The odd-sector version of `em_streamField`.** -/
theorem em_streamField_odd (ho : ∀ w, Ψ (conj w) = -Ψ w) :
    VK.em κ (VK.toVκ κ (streamField Ψ c₀ ξL h κ)) = flatFeatureO (streamFlat κ Ψ) := by
  rw [flatFeatureO, oddExt_streamFlat ho, em_streamField_full h κ]

end Stream

/-! ## 4. Linearity of `flatFeatureFull` -/

lemma curlFnFull_add' (F G : Flat) : curlFnFull (F + G) = curlFnFull F + curlFnFull G := by
  funext x; simp only [curlFnFull, Pi.add_apply]; ring

lemma velFnFull_add' (F G : Flat) : velFnFull (F + G) = velFnFull F + velFnFull G := by
  funext x; ext k; fin_cases k <;>
    simp only [velFnFull, Pi.add_apply, PiLp.add_apply, PiLp.toLp_apply] <;> simp <;> ring

lemma curlFnFull_smul' (c : ℂ) (F : Flat) : curlFnFull (c • F) = c • curlFnFull F := by
  funext x; simp only [curlFnFull, Pi.smul_apply, smul_eq_mul]; ring

lemma velFnFull_smul' (c : ℂ) (F : Flat) : velFnFull (c • F) = c • velFnFull F := by
  funext x; ext k; fin_cases k <;>
    simp only [velFnFull, Pi.smul_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul] <;>
    simp <;> ring

lemma fl2Full_add' {F G : Flat} (hF : FL2Full F) (hG : FL2Full G) : FL2Full (F + G) :=
  ⟨by rw [curlFnFull_add']; exact hF.1.add hG.1, by rw [velFnFull_add']; exact hF.2.add hG.2⟩

lemma fl2Full_smul' (c : ℂ) {F : Flat} (hF : FL2Full F) : FL2Full (c • F) :=
  ⟨by rw [curlFnFull_smul']; exact hF.1.const_smul c, by rw [velFnFull_smul']; exact hF.2.const_smul c⟩

theorem flatFeatureFull_add' {F G : Flat} (hF : FL2Full F) (hG : FL2Full G) :
    flatFeatureFull (F + G) = flatFeatureFull F + flatFeatureFull G := by
  rw [flatFeatureFull_of (fl2Full_add' hF hG), flatFeatureFull_of hF, flatFeatureFull_of hG,
    ← WithLp.toLp_add]
  congr 1
  refine Prod.ext ?_ ?_
  · show _ = hF.1.toLp _ + hG.1.toLp _
    rw [← MemLp.toLp_add hF.1 hG.1]
    exact MemLp.toLp_congr (fl2Full_add' hF hG).1 (hF.1.add hG.1)
      (ae_of_all _ fun x => by rw [curlFnFull_add'])
  · show _ = hF.2.toLp _ + hG.2.toLp _
    rw [← MemLp.toLp_add hF.2 hG.2]
    exact MemLp.toLp_congr (fl2Full_add' hF hG).2 (hF.2.add hG.2)
      (ae_of_all _ fun x => by rw [velFnFull_add'])

theorem flatFeatureFull_smul' (c : ℂ) {F : Flat} (hF : FL2Full F) :
    flatFeatureFull (c • F) = c • flatFeatureFull F := by
  rw [flatFeatureFull_of (fl2Full_smul' c hF), flatFeatureFull_of hF, ← WithLp.toLp_smul]
  congr 1
  refine Prod.ext ?_ ?_
  · show _ = c • hF.1.toLp _
    rw [← MemLp.toLp_const_smul c hF.1]
    exact MemLp.toLp_congr (fl2Full_smul' c hF).1 (hF.1.const_smul c)
      (ae_of_all _ fun x => by rw [curlFnFull_smul'])
  · show _ = c • hF.2.toLp _
    rw [← MemLp.toLp_const_smul c hF.2]
    exact MemLp.toLp_congr (fl2Full_smul' c hF).2 (hF.2.const_smul c)
      (ae_of_all _ fun x => by rw [velFnFull_smul'])

/-! ## 5. The curl and velocity halves at any κ -/

lemma curlFnFull_curlHalf (F : Flat) : curlFnFull ![F 0, 0, 0] = curlFnFull F := by
  funext x; simp [curlFnFull]

lemma velFnFull_curlHalf (F : Flat) : velFnFull ![F 0, 0, 0] = 0 := by
  funext x; ext k; fin_cases k <;> simp [velFnFull]

lemma curlFnFull_velHalf (F : Flat) : curlFnFull ![0, F 1, F 2] = 0 := by
  funext x; simp [curlFnFull]

lemma velFnFull_velHalf (F : Flat) : velFnFull ![0, F 1, F 2] = velFnFull F := by
  funext x; ext k; fin_cases k <;> simp [velFnFull]

lemma fl2Full_curlHalf {F : Flat} (hF : FL2Full F) : FL2Full ![F 0, 0, 0] :=
  ⟨by rw [curlFnFull_curlHalf]; exact hF.1, by rw [velFnFull_curlHalf]; exact MemLp.zero⟩

lemma fl2Full_velHalf {F : Flat} (hF : FL2Full F) : FL2Full ![0, F 1, F 2] :=
  ⟨by rw [curlFnFull_velHalf]; exact MemLp.zero, by rw [velFnFull_velHalf]; exact hF.2⟩

section Halves
variable {κ : ℝ} [Fact (0 < κ)] {v : VK.Vκ κ} {F : Flat} (hF : FL2Full F)
  (hv : VK.em κ v = flatFeatureFull F)
include hF hv

lemma flatFeatureFull_curlHalf :
    flatFeatureFull ![F 0, 0, 0] = WithLp.toLp 2 (VK.curlMap κ v, (0 : VK.Mass)) := by
  have h1 : MemLp (curlFnFull ![F 0, 0, 0]) 2 dx := by rw [curlFnFull_curlHalf]; exact hF.1
  have h2 : MemLp (velFnFull ![F 0, 0, 0]) 2 dx := by rw [velFnFull_curlHalf]; exact MemLp.zero
  rw [flatFeatureFull_of ⟨h1, h2⟩]
  rw [VK.em_apply, flatFeatureFull_of hF] at hv
  have hc : VK.curlMap κ v = hF.1.toLp _ := congrArg (fun p => (WithLp.ofLp p).1) hv
  congr 1
  refine Prod.ext ?_ ?_
  · show h1.toLp _ = VK.curlMap κ v
    rw [hc]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by rw [curlFnFull_curlHalf])
  · show h2.toLp _ = 0
    exact Lp.ext ((MemLp.coeFn_toLp h2).trans
      (by rw [velFnFull_curlHalf]; exact (Lp.coeFn_zero _ _ _).symm))

lemma flatFeatureFull_velHalf :
    flatFeatureFull ![0, F 1, F 2] =
      WithLp.toLp 2 ((0 : VK.CurlL2), ((Real.sqrt κ : ℝ) : ℂ) • VK.ι κ v) := by
  have h1 : MemLp (curlFnFull ![0, F 1, F 2]) 2 dx := by rw [curlFnFull_velHalf]; exact MemLp.zero
  have h2 : MemLp (velFnFull ![0, F 1, F 2]) 2 dx := by rw [velFnFull_velHalf]; exact hF.2
  rw [flatFeatureFull_of ⟨h1, h2⟩]
  rw [VK.em_apply, flatFeatureFull_of hF] at hv
  have hc : ((Real.sqrt κ : ℝ) : ℂ) • VK.ι κ v = hF.2.toLp _ :=
    congrArg (fun p => (WithLp.ofLp p).2) hv
  congr 1
  refine Prod.ext ?_ ?_
  · show h1.toLp _ = 0
    exact Lp.ext ((MemLp.coeFn_toLp h1).trans
      (by rw [curlFnFull_velHalf]; exact (Lp.coeFn_zero _ _ _).symm))
  · show h2.toLp _ = ((Real.sqrt κ : ℝ) : ℂ) • VK.ι κ v
    rw [hc]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by rw [velFnFull_velHalf])

/-- **The curl half represents 𝒦 at any κ**: ⟪em u, (curl v, 0)⟫ = ⟪u, 𝒦 v⟫. -/
theorem inner_em_curlHalf (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeatureFull ![F 0, 0, 0]) = inner ℂ u (VK.gradOp κ v) := by
  rw [flatFeatureFull_curlHalf hF hv, VK.em_apply, VK.inner_gradOp, WithLp.prod_inner_apply]
  simp only [inner_zero_right, add_zero]
  exact VK.inner_curlMap κ u v

/-- **The velocity half represents κ𝒩 at any κ**: ⟪em u, (0, √κ ι v)⟫ = κ ⟪u, 𝒩 v⟫. -/
theorem inner_em_velHalf (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeatureFull ![0, F 1, F 2]) = (κ : ℂ) * inner ℂ u (VK.massOp κ v) := by
  rw [flatFeatureFull_velHalf hF hv, VK.em_apply, VK.inner_massOp, WithLp.prod_inner_apply]
  simp only [inner_zero_right, zero_add, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (Fact.out : 0 < κ))]

end Halves

end SepRep
end Karman.Wake

#print axioms Karman.Wake.SepRep.lapLP_conj_odd
#print axioms Karman.Wake.SepRep.evenExt_streamFlat
#print axioms Karman.Wake.SepRep.oddExt_streamFlat
#print axioms Karman.Wake.SepRep.em_streamField_full
#print axioms Karman.Wake.SepRep.em_streamField_odd
#print axioms Karman.Wake.SepRep.flatFeatureFull_add'
#print axioms Karman.Wake.SepRep.inner_em_curlHalf
#print axioms Karman.Wake.SepRep.inner_em_velHalf
