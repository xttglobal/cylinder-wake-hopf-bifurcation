import Karman.SectorTransfer

/-! # Transfer of `means`, `second` and `reduction` to the −1 sector

Continues SectorTransfer.lean. `second` is pulled back along any linear isometry
(`second_pullback`); the `phase_join` data of `reduction` are pushed to the sector by composing the
real maps into `E` with the projection `proj` (`phase_join_sector`). -/

noncomputable section
namespace Karman.Wake
open Set Filter Metric MeasureTheory
open scoped Topology Real InnerProduct
open JetData
open Incident

/-- The `second` data of `cylinder_second` pulled back along a linear isometry. -/
theorem second_pullback {E E' F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace F] (ι : E' →ₗᵢ[ℂ] E) (l ω : ℝ) (P Z x y : E') (H : ℂ) (U : F →L[ℂ] F)
    (mprod : Products) (record : DoubleData)
    (second : binder_type% second in (cylinder_second (E := E) (F := F) (G := G) l ω (ι P) (ι Z)
      (ι x) (ι y) H U mprod record)) :
    binder_type% second in (cylinder_second (E := E') (F := F) (G := G) l ω P Z x y H U mprod record) := by
  dsimp only at second ⊢
  obtain ⟨h₀, d₀, B, L, a, b, c, d, hH, fixed, hpp, hzz, hen, hem, hE, hF, hB, hL, hT, mixed⟩ := second
  refine ⟨h₀, d₀, B.compl₁₂ (ι.toLinearMap.restrictScalars ℝ) (ι.toLinearMap.restrictScalars ℝ),
    L.compl₁₂ (ι.toLinearMap.restrictScalars ℝ) (ι.toLinearMap.restrictScalars ℝ),
    fun v => a (ι v), fun v => b (ι v), c, d, ?_⟩
  have hBc : ∀ v w, (B.compl₁₂ (ι.toLinearMap.restrictScalars ℝ) (ι.toLinearMap.restrictScalars ℝ)) v w =
      B (ι v) (ι w) := fun _ _ => rfl
  have hLc : ∀ v w, (L.compl₁₂ (ι.toLinearMap.restrictScalars ℝ) (ι.toLinearMap.restrictScalars ℝ)) v w =
      L (ι v) (ι w) := fun _ _ => rfl
  simp only [hBc, hLc, LinearIsometry.map_add]
  refine ⟨hH, fixed, hpp, hzz, fun v => by simpa only [LinearIsometry.norm_map] using hen (ι v), hem,
    fun v => hE (ι v), hF, fun v w => hB (ι v) (ι w),
    fun v w z => by simpa only [LinearIsometry.norm_map] using hL (ι v) (ι w) z,
    fun v w => by simpa only [LinearIsometry.norm_map] using hT (ι v) (ι w),
    by simpa only [LinearIsometry.norm_map] using mixed⟩

namespace Sector
open StreamPencil

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R : E ≃ₗᵢ[ℂ] E} (hR : ∀ x, R (R x) = x)

theorem norm_modeP_sub {P : ℝ → StreamPencil E} {l : ℝ} (hO : OddData R (P l)) {C₀ : ℕ → ℕ → E}
    (hC : ∀ l j, R (C₀ l j) = -C₀ l j) (a : ℂ) :
    ‖modeP (realS hR P l) a - compTrial (colS hR C₀ 0)‖ = ‖modeP (P l) a - compTrial (C₀ 0)‖ := by
  rw [Submodule.coe_norm, Submodule.coe_sub, modeP_realS hR hO, coe_compTrial_colS hR hC]

theorem compressL_apply (T : E →L[ℂ] E) (x : odd R) : compressL hR T x = proj hR (T x) :=
  Subtype.ext (by rw [coe_compressL, coe_proj])

/-- `proj` as a real-linear map. -/
def projR : E →L[ℝ] odd R :=
  ContinuousLinearMap.mk ((proj hR).toLinearMap.restrictScalars ℝ) (proj hR).continuous

theorem projR_apply (x : E) : projR hR x = proj hR x := rfl

/-- The `phase_join` data pushed to the sector. -/
theorem phase_join_sector {b : ℝ → Flow} {μ μ' : ℝ → ℂ} {l w q p : ℝ} {A B C H D : ℂ}
    {Lp : StreamPencil E} (hO : OddData R Lp) {v₀ z₀ : E} {v₀' z₀' : odd R}
    (hv : (v₀' : E) = v₀) (hz : (z₀' : E) = z₀)
    {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Xw : Type} [NormedAddCommGroup Xw] [NormedSpace ℝ Xw] [CompleteSpace Xw]
    {Dom Cod : Type} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup Cod] [NormedSpace ℝ Cod] {T₀ : Dom →L[ℝ] Cod}
    (hμ : μ' =ᶠ[𝓝 l] μ)
    (data : binder_type% data in (phase_join (b := b) (μ := μ) (l := l) (w := w) (q := q) (p := p)
      (L := Lp) (v₀ := v₀) (z₀ := z₀) (A := A) (B := B) (C := C) (H := H) (D := D)
      (X := X) (F := F) (Xw := Xw) (T₀ := T₀))) :
    binder_type% data in (phase_join (b := b) (μ := μ') (l := l) (w := w) (q := q) (p := p)
      (L := Lp.compress hR) (v₀ := v₀') (z₀ := z₀') (A := A) (B := B) (C := C) (H := H) (D := D)
      (X := X) (F := F) (Xw := Xw) (T₀ := T₀)) := by
  obtain ⟨T, B₀, N, v, Y₁, V₁, Rr, U, v₁, J₀, d, h, fa, fh, rep, M, a, c, Pk, Pm, Pp, G, r,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := data
  have hY : ∀ y, ((projR hR).comp Y₁) y = proj hR (Y₁ y) := fun _ => rfl
  have hMP : modeProj ((projR hR).comp Y₁) z₀' D = modeProj Y₁ z₀ D := by
    ext y
    rw [mode_proj, mode_proj, hY, inner_proj, hz]
  refine ⟨T, B₀, N, v, (projR hR).comp Y₁, fun x => proj hR (V₁ x), Rr, U, v₁, J₀, d, h, fa, fh, rep,
    M, a, c, Pk, Pm, Pp, G, r, h1, fun x => ?_, h3, h4, h5, h6, h7, h8, h9, fun x => ?_, ?_, ?_, h13,
    h14, h15, h16, by rw [hMP]; exact h17, h18, h19, h20, ?_, ?_, h23, h24, h25, h26, h27, h28, h29,
    h30, h31, h32, h33⟩
  · rw [hY, h2 x, map_smul, scalar_compress hR hO, op_compress, compressL_proj_comm hR (op_comm hO _)]
  · rw [hY, hY, h10 x, map_smul]
  · filter_upwards [h11, hμ] with s hs he
    rw [he]
    exact hs
  · rw [hY, h12, map_smul]
    congr 1
    rw [show (Lp.compress hR).M = compressL hR Lp.M from rfl, compressL_apply, hv]
  · rw [hY, inner_proj, hz]
    exact h21
  · rw [hY, inner_proj, hz]
    exact h22

end Sector

#print axioms second_pullback
#print axioms Sector.phase_join_sector
#print axioms Sector.norm_modeP_sub

end Karman.Wake
