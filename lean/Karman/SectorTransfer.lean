import Karman.Main
import Karman.SectorPencil

/-! # Transfer of `cylinder_wake`'s binders to the −1 sector of a unitary involution

`R : E ≃ₗᵢ[ℂ] E` with `R ∘ R = id`; `odd R = {x | R x = -x}` (SectorPencil.lean).

* `proj hR : E →L[ℂ] odd R` is the odd part `x ↦ (x − R x)/2` (the orthogonal projection on
  `odd R`; norm at most 1, the identity on `odd R`).
* `compressL hR : (E →L[ℂ] E) →L[ℂ] (odd R →L[ℂ] odd R)`, `T ↦ proj ∘ T ∘ incl`; it is the
  restriction `res T` when `T` commutes with `R` (`compressL_eq_res`).
* `StreamPencil.compress hR A`: the pencil with operators compressed and data vectors projected;
  it is `A.restrict h` when `A` has the parity data `h : OddData R A` (`compress_eq_restrict`).
  The sector families are `realS hR realP l := (realP l).compress hR` and likewise `frozenS`;
  they are defined at every parameter, and agree with the restricted pencils where the parity
  data hold.

Per binder of `cylinder_wake` (Main.lean) a theorem turns the binder for `realP`, `frozenP`, `V`,
`C₀`, `em` on `E` into the binder for `realS`, `frozenS`, `proj ∘ V`, `proj ∘ C₀`,
`em ∘ incl` on `odd R`. -/

noncomputable section
namespace Karman.Wake
open Set Filter Metric MeasureTheory
open scoped Topology Real InnerProduct
open JetData
open Incident

namespace Sector

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {R : E ≃ₗᵢ[ℂ] E}

/-- The odd part, as a map into the sector. -/
def proj (hR : ∀ x, R (R x) = x) : E →L[ℂ] odd R :=
  ((2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ E - (R.toContinuousLinearEquiv : E →L[ℂ] E))).codRestrict
    (odd R) (fun x => po_mem hR x)

variable (hR : ∀ x, R (R x) = x)

theorem coe_proj (x : E) : ((proj hR x : odd R) : E) = po R x := rfl

theorem coe_proj_of_odd {x : E} (hx : R x = -x) : ((proj hR x : odd R) : E) = x := po_of_odd hx

theorem proj_coe (x : odd R) : proj hR (x : E) = x := Subtype.ext (po_of_odd x.2)

theorem norm_po_le (x : E) : ‖po R x‖ ≤ ‖x‖ := by
  rw [po, norm_smul, norm_inv, Complex.norm_ofNat]
  have h := norm_sub_le x (R x)
  rw [LinearIsometryEquiv.norm_map] at h
  linarith

theorem norm_proj_le (x : E) : ‖proj hR x‖ ≤ ‖x‖ := by
  rw [Submodule.coe_norm, coe_proj]
  exact norm_po_le x

theorem inner_proj (u : odd R) (x : E) : inner ℂ u (proj hR x) = inner ℂ (u : E) x := by
  rw [Submodule.coe_inner, coe_proj, inner_po hR u.2]

/-- Compression to the sector. -/
def compressL : (E →L[ℂ] E) →L[ℂ] (odd R →L[ℂ] odd R) :=
  (ContinuousLinearMap.compL ℂ (odd R) E (odd R) (proj hR)).comp
    ((ContinuousLinearMap.compL ℂ (odd R) E E).flip (odd R).subtypeL)

theorem coe_compressL (T : E →L[ℂ] E) (x : odd R) :
    ((compressL hR T x : odd R) : E) = po R (T x) := rfl

theorem compressL_eq_res {T : E →L[ℂ] E} (hT : ∀ x, R (T x) = T (R x)) :
    compressL hR T = res T hT := by
  ext x
  rw [coe_compressL, coe_res]
  exact po_of_odd (by rw [hT, (mem_odd R).1 x.2, map_neg])

theorem inner_compressL (T : E →L[ℂ] E) (x y : odd R) :
    inner ℂ y (compressL hR T x) = inner ℂ (y : E) (T x) := by
  rw [Submodule.coe_inner, coe_compressL, inner_po hR y.2]

theorem norm_compressL_apply_le (T : E →L[ℂ] E) (x : odd R) :
    ‖compressL hR T x‖ ≤ ‖T x‖ := by
  rw [Submodule.coe_norm, coe_compressL]
  exact norm_po_le _

end Sector

namespace StreamPencil
open Sector

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {R : E ≃ₗᵢ[ℂ] E}

/-- The compressed pencil on the sector. -/
def compress (A : StreamPencil E) (hR : ∀ x, R (R x) = x) : StreamPencil (odd R) where
  L := compressL hR A.L
  M := compressL hR A.M
  u := proj hR A.u
  z := proj hR A.z
  U t := proj hR (A.U t)
  Z t := proj hR (A.Z t)

variable (hR : ∀ x, R (R x) = x) {A : StreamPencil E}

theorem compress_eq_restrict (h : OddData R A) : A.compress hR = A.restrict h := by
  have hL := compressL_eq_res hR h.L
  have hM := compressL_eq_res hR h.M
  unfold compress restrict
  rw [hL, hM]
  congr 1
  · exact Subtype.ext (po_of_odd h.u)
  · exact Subtype.ext (po_of_odd h.z)
  · funext t; exact Subtype.ext (po_of_odd (h.U t))
  · funext t; exact Subtype.ext (po_of_odd (h.Z t))

variable [CompleteSpace E]

theorem scalar_compress (h : OddData R A) : (A.compress hR).scalar = A.scalar := by
  funext t
  rw [compress_eq_restrict hR h]
  exact scalar_restrict h t

theorem primal_compress (h : OddData R A) (t : ℂ) :
    (((A.compress hR).primal t : odd R) : E) = A.primal t := by
  rw [compress_eq_restrict hR h]
  exact primal_restrict h t

theorem dual_compress (h : OddData R A) (s : ℂ) :
    (((A.compress hR).dual s : odd R) : E) = A.dual s := by
  rw [compress_eq_restrict hR h]
  exact dual_restrict h s

end StreamPencil

namespace Sector
open StreamPencil

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {R : E ≃ₗᵢ[ℂ] E}
variable (hR : ∀ x, R (R x) = x)

/-- The real family on the sector. -/
abbrev realS (P : ℝ → StreamPencil E) (l : ℝ) : StreamPencil (odd R) := (P l).compress hR

/-- The frozen family on the sector. -/
abbrev frozenS (F : ℝ → ℂ → StreamPencil E) (l : ℝ) (z : ℂ) : StreamPencil (odd R) :=
  (F l z).compress hR

/-- The trial columns on the sector. -/
abbrev colS (V : ℕ → ℕ → E) (l j : ℕ) : odd R := proj hR (V l j)

/-- The embedding restricted to the sector. -/
abbrev emS {Feature : Type} [NormedAddCommGroup Feature] [InnerProductSpace ℂ Feature]
    (em : E →ₗᵢ[ℂ] Feature) : odd R →ₗᵢ[ℂ] Feature :=
  em.comp (odd R).subtypeₗᵢ

theorem I_mem_nhds {l : ℝ} (hl : l ∈ J) : I ∈ 𝓝 l := by
  obtain ⟨h1, h2⟩ := hl
  exact Icc_mem_nhds (by linarith) (by linarith)

theorem J_sub_I : J ⊆ I := fun _ hl => mem_of_mem_nhds (I_mem_nhds hl)

variable [CompleteSpace E] {P : ℝ → StreamPencil E}

theorem movingScalar_realS {l : ℝ} (h : OddData R (P l)) :
    movingScalar (realS hR P) l = movingScalar P l :=
  scalar_compress hR h

theorem selected_realS {l : ℝ} (h : OddData R (P l)) :
    selected (realS hR P l).scalar = selected (P l).scalar := by
  rw [scalar_compress hR h]

theorem tracked_realS (hodd : ∀ l ∈ I, OddData R (P l)) {l : ℝ} (hl : l ∈ I) :
    tracked (movingScalar (realS hR P)) l = tracked (movingScalar P) l := by
  unfold tracked
  rw [movingScalar_realS hR (hodd l hl)]

theorem tracked_realS_nhds (hodd : ∀ l ∈ I, OddData R (P l)) {l : ℝ} (hl : l ∈ J) :
    tracked (movingScalar (realS hR P)) =ᶠ[𝓝 l] tracked (movingScalar P) := by
  filter_upwards [I_mem_nhds hl] with s hs
  exact tracked_realS hR hodd hs

/-- `Crossing` reads `μ` only near `J`. -/
theorem crossing_congr {b : ℝ → Flow} {μ ν : ℝ → ℂ} (h : ∀ t ∈ J, μ =ᶠ[𝓝 t] ν) {l w : ℝ}
    (hc : Crossing b μ l w) : Crossing b ν l w := by
  obtain ⟨h1, hl, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  have e : ∀ t ∈ J, μ t = ν t := fun t ht => (h t ht).eq_of_nhds
  have d : ∀ t ∈ J, deriv μ t = deriv ν t := fun t ht => (h t ht).deriv_eq
  refine ⟨fun t ht => ?_, hl, by rw [← e l hl]; exact h2, fun t ht => by rw [← e t ht]; exact h3 t ht,
    fun t ht => by rw [← e t ht]; exact h4 t ht, h5, by rw [← d l hl]; exact h6, h7, h8, h9⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 t ht
  rw [← e t ht, ← d t ht]
  exact ⟨a1, a2, a3, (h t ht).differentiableAt_iff.mp a4, a5⟩

theorem crossing_realS (hodd : ∀ l ∈ I, OddData R (P l)) {b : ℝ → Flow} {l w : ℝ} :
    Crossing b (tracked (movingScalar (realS hR P))) l w ↔ Crossing b (tracked (movingScalar P)) l w :=
  ⟨crossing_congr fun _ ht => tracked_realS_nhds hR hodd ht,
    crossing_congr fun _ ht => (tracked_realS_nhds hR hodd ht).symm⟩

theorem modeP_realS {l : ℝ} (h : OddData R (P l)) (a : ℂ) :
    ((modeP (realS hR P l) a : odd R) : E) = modeP (P l) a := by
  unfold modeP
  rw [Submodule.coe_smul, scalar_compress hR h, primal_compress hR h]

theorem modeZ_realS {l : ℝ} (h : OddData R (P l)) (a : ℂ) :
    ((modeZ (realS hR P l) a : odd R) : E) = modeZ (P l) a := by
  unfold modeZ
  rw [Submodule.coe_smul, scalar_compress hR h, dual_compress hR h]

theorem compTrial_colS (V : ℕ → ℕ → E) (k : ℕ) :
    compTrial (colS hR V k) = proj hR (compTrial (V k)) := by
  simp only [compTrial, colS, map_add, map_smul]

theorem coe_compTrial_colS {V : ℕ → ℕ → E} (hV : ∀ l j, R (V l j) = -V l j) (k : ℕ) :
    ((compTrial (colS hR V k) : odd R) : E) = compTrial (V k) := by
  rw [compTrial_colS]
  apply coe_proj_of_odd
  simp only [compTrial, map_add, map_smul, hV, smul_neg, neg_add]

theorem modeD_realS {l : ℝ} (v z : odd R) :
    modeD (realS hR P l) v z = modeD (P l) v z := by
  unfold modeD
  rw [show (realS hR P l).M = compressL hR (P l).M from rfl, inner_compressL]

theorem modeNorm_realS {l : ℝ} (v : odd R) :
    modeNorm (realS hR P l) v = modeNorm (P l) v := by
  unfold modeNorm
  rw [modeD_realS]

/-! ### `hJet`, `hCompression`, `hMass` -/

section Cols
variable {Feature : Type} [NormedAddCommGroup Feature] [InnerProductSpace ℂ Feature]
  [CompleteSpace Feature]

theorem stressRep_emS (em : E →ₗᵢ[ℂ] Feature) (rT : ℕ → ℕ → Feature) (k i : ℕ) :
    stressRep (emS em) rT k i = proj hR (stressRep em rT k i) := by
  refine ext_inner_left ℂ fun x => ?_
  rw [stress_rep, inner_proj, stress_rep]
  rfl

theorem hJet_sector {V : ℕ → ℕ → E} (hV : ∀ l j, R (V l j) = -V l j) {em : E →ₗᵢ[ℂ] Feature}
    {rT : ℕ → ℕ → Feature} (hJet : JetCertified V em rT) :
    JetCertified (colS hR V) (emS em) rT := by
  have e : ∀ k j, (emS em) (colS hR V k j) = em (V k j) := fun k j => by
    show em ((proj hR (V k j) : odd R) : E) = em (V k j)
    rw [coe_proj_of_odd hR (hV k j)]
  unfold JetCertified at hJet ⊢
  simp only [e]
  exact hJet

end Cols

theorem hCompression_sector {V C₀ : ℕ → ℕ → E}
    (hCompression : ∀ l ≤ 1, ∀ j ∈ [0,1,3], ‖V l j - C₀ l j‖ < nano l j) :
    ∀ l ≤ 1, ∀ j ∈ [0,1,3], ‖colS hR V l j - colS hR C₀ l j‖ < nano l j := by
  intro l hl j hj
  have h := norm_proj_le hR (V l j - C₀ l j)
  rw [map_sub] at h
  exact h.trans_lt (hCompression l hl j hj)

theorem hMass_sector {C₀ : ℕ → ℕ → E} (hC : ∀ l j, R (C₀ l j) = -C₀ l j)
    (hMass : 1.803^2 < modeNorm (P LC) (C₀ 0 0) ^ 2 ∧ modeNorm (P LC) (C₀ 0 0) ^ 2 < 1.804^2) :
    1.803^2 < modeNorm (realS hR P LC) (colS hR C₀ 0 0) ^ 2 ∧
      modeNorm (realS hR P LC) (colS hR C₀ 0 0) ^ 2 < 1.804^2 := by
  rw [modeNorm_realS, coe_proj_of_odd hR (hC 0 0)]
  exact hMass

/-! ### `move_pair` data, `variation`, `speed` -/

theorem move_pair_sector {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {W : E →L[ℂ] E} {W' : odd R →L[ℂ] odd R} (hW : ∀ x y : odd R, inner ℂ y (W' x) = inner ℂ (y : E) (W x))
    {U Z : E} (hU : R U = -U) (hZ : R Z = -Z) {sw : ℕ → ℝ} {a b : ℝ}
    (data : binder_type% data in (move_pair (G := G) (H := H) W U Z sw a b)) :
    binder_type% data in (move_pair (G := G) (H := H) W' (proj hR U) (proj hR Z) sw a b) := by
  obtain ⟨f, g, P, Q, hf, hg, heq, hUZ, hZ', hU', hxy⟩ := data
  have eU := coe_proj_of_odd hR hU
  have eZ := coe_proj_of_odd hR hZ
  refine ⟨f, g, fun x y => P x y, fun x y => Q x y, hf, hg, fun x y => by rw [hW]; exact heq x y,
    ?_, fun x => ?_, fun y => ?_, fun x y => ?_⟩
  · simp only [eU, eZ]; exact hUZ
  · simp only [eZ]; exact hZ' x
  · simp only [eU]; exact hU' y
  · exact hxy x y

/-- Continuity of the real scalar action on the sector operators (`r • T = (r : ℂ) • T`); instance
search does not find it through the submodule's real structure. Used as a local instance. -/
theorem continuousSMul_real_odd : ContinuousSMul ℝ (↥(odd R) →L[ℂ] ↥(odd R)) := ⟨by
  have e : (fun p : ℝ × (↥(odd R) →L[ℂ] ↥(odd R)) => p.1 • p.2) =
      fun p => ((p.1 : ℂ)) • p.2 := by
    funext p; ext x; rfl
  rw [e]
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

attribute [local instance] continuousSMul_real_odd

/-- `compressL` as a real-linear map. -/
def compressR : (E →L[ℂ] E) →L[ℝ] (↥(odd R) →L[ℂ] ↥(odd R)) :=
  ContinuousLinearMap.mk ((compressL hR).toLinearMap.restrictScalars ℝ) (compressL hR).continuous

theorem deriv_compress_real {f : ℝ → E →L[ℂ] E} {l : ℝ} (hf : DifferentiableAt ℝ f l) :
    deriv (fun s => compressL hR (f s)) l = compressL hR (deriv f l) := by
  have h1 : HasFDerivAt (compressL hR) (compressR hR) (f l) := (compressR hR).hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (F := E →L[ℂ] E) (E := ↥(odd R) →L[ℂ] ↥(odd R)) l h1
    hf.hasDerivAt).deriv

theorem deriv_compress_complex {f : ℂ → E →L[ℂ] E} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    deriv (fun s => compressL hR (f s)) z = compressL hR (deriv f z) := by
  have h1 : HasFDerivAt (compressL hR) (compressL hR) (f z) := (compressL hR).hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (F := E →L[ℂ] E) (E := ↥(odd R) →L[ℂ] ↥(odd R)) z h1
    hf.hasDerivAt).deriv

theorem contDiffAt_compress_real {f : ℝ → E →L[ℂ] E} {l : ℝ} (hf : ContDiffAt ℝ 1 f l) :
    ContDiffAt ℝ 1 (fun s => compressL hR (f s)) l := by
  have h1 : ContDiff ℝ 1 (compressL hR) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℂ] E) (F := ↥(odd R) →L[ℂ] ↥(odd R)) (compressR hR)
  exact ContDiffAt.comp (F := E →L[ℂ] E) (G := ↥(odd R) →L[ℂ] ↥(odd R)) l h1.contDiffAt hf

theorem contDiffAt_compress_complex {f : ℂ → E →L[ℂ] E} {z : ℂ} (hf : ContDiffAt ℂ 1 f z) :
    ContDiffAt ℂ 1 (fun s => compressL hR (f s)) z := by
  have h1 : ContDiff ℂ 1 (compressL hR) :=
    ContinuousLinearMap.contDiff (𝕜 := ℂ) (E := E →L[ℂ] E) (F := ↥(odd R) →L[ℂ] ↥(odd R)) (compressL hR)
  exact ContDiffAt.comp (F := E →L[ℂ] E) (G := ↥(odd R) →L[ℂ] ↥(odd R)) z h1.contDiffAt hf

theorem movement_sector {F : ℝ → ℂ → StreamPencil E} {l : ℝ}
    (hP : DifferentiableAt ℝ (fun s => (P s).L) l) (hF : DifferentiableAt ℂ (fun z => (F l z).L) (l : ℂ)) :
    movement (realS hR P) (frozenS hR F) l = compressL hR (movement P F l) := by
  unfold movement
  rw [map_sub]
  exact congrArg₂ _ (deriv_compress_real hR hP) (deriv_compress_complex hR hF)

variable {F : ℝ → ℂ → StreamPencil E}

theorem variation_sector (hodd : ∀ l ∈ I, OddData R (P l)) {MovIn MovOut : Type}
    [NormedAddCommGroup MovIn] [NormedSpace ℝ MovIn] [NormedAddCommGroup MovOut] [NormedSpace ℝ MovOut]
    (variation : ∀ l ∈ J,
      F l l = P l ∧ ContDiffAt ℝ 1 (fun s => (P s).L) l ∧
      (∀ s, (P s).M = (P l).M) ∧
      (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (fun s => (F l s).L) z) ∧
      (∀ s, (F l s).M = (P l).M) ∧
      let A := P l
      let t := selected A.scalar
      let W := movement P F l
      binder_type% data in (move_pair (G := MovIn) (H := MovOut)
        W (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920)) :
    ∀ l ∈ J,
      frozenS hR F l l = realS hR P l ∧ ContDiffAt ℝ 1 (fun s => (realS hR P s).L) l ∧
      (∀ s, (realS hR P s).M = (realS hR P l).M) ∧
      (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (fun s => (frozenS hR F l s).L) z) ∧
      (∀ s, (frozenS hR F l s).M = (realS hR P l).M) ∧
      let A := realS hR P l
      let t := selected A.scalar
      let W := movement (realS hR P) (frozenS hR F) l
      binder_type% data in (move_pair (G := MovIn) (H := MovOut)
        W (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920) := by
  intro l hl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := variation l hl
  have hO := hodd l (J_sub_I hl)
  have hF : ContDiffAt ℂ 1 (fun s => (F l s).L) (l : ℂ) := h4 l (mem_closedBall_self (by norm_num))
  refine ⟨by show (F l l).compress hR = (P l).compress hR; rw [h1],
    contDiffAt_compress_real hR h2,
    fun s => by show compressL hR (P s).M = compressL hR (P l).M; rw [h3 s],
    fun z hz => contDiffAt_compress_complex hR (h4 z hz),
    fun s => by show compressL hR (F l s).M = compressL hR (P l).M; rw [h5 s], ?_⟩
  dsimp only
  rw [movement_sector hR (h2.differentiableAt one_ne_zero) (hF.differentiableAt one_ne_zero),
    selected_realS hR hO]
  exact move_pair_sector hR (inner_compressL hR _) (hO.U _) (hO.Z _) h6

theorem speed_sector (hodd : ∀ l ∈ I, OddData R (P l)) {MovIn MovOut : Type}
    [NormedAddCommGroup MovIn] [NormedSpace ℝ MovIn] [NormedAddCommGroup MovOut] [NormedSpace ℝ MovOut]
    {b : ℝ → Flow}
    (hdiff : ∀ l ∈ J, DifferentiableAt ℝ (fun s => (P s).L) l ∧
      DifferentiableAt ℂ (fun z => (F l z).L) (l : ℂ))
    (speed : ∀ l w, Crossing b (tracked (movingScalar P)) l w → ‖selected (P l).scalar‖ < 0.000597 →
      (let A := P l
       let t := selected A.scalar
       let W := movement P F l
       binder_type% data in (move_pair (G := MovIn) (H := MovOut)
         W (A.U t) (A.Z (star t)) chainSw 0.00000684 0.000466))) :
    ∀ l w, Crossing b (tracked (movingScalar (realS hR P))) l w →
      ‖selected (realS hR P l).scalar‖ < 0.000597 →
      (let A := realS hR P l
       let t := selected A.scalar
       let W := movement (realS hR P) (frozenS hR F) l
       binder_type% data in (move_pair (G := MovIn) (H := MovOut)
         W (A.U t) (A.Z (star t)) chainSw 0.00000684 0.000466)) := by
  intro l w hc hs
  have hc' := (crossing_realS hR hodd).1 hc
  have hl : l ∈ J := hc'.2.1
  have hO := hodd l (J_sub_I hl)
  rw [selected_realS hR hO] at hs
  have h6 := speed l w hc' hs
  dsimp only at h6 ⊢
  rw [movement_sector hR (hdiff l hl).1 (hdiff l hl).2, selected_realS hR hO]
  exact move_pair_sector hR (inner_compressL hR _) (hO.U _) (hO.Z _) h6

/-! ### `remainders`, `patch` -/

theorem compress_U {A : StreamPencil E} (t : ℂ) : (A.compress hR).U t = proj hR (A.U t) := rfl
theorem compress_Z {A : StreamPencil E} (t : ℂ) : (A.compress hR).Z t = proj hR (A.Z t) := rfl
theorem compress_u {A : StreamPencil E} : (A.compress hR).u = proj hR A.u := rfl
theorem compress_z {A : StreamPencil E} : (A.compress hR).z = proj hR A.z := rfl

theorem op_compress (A : StreamPencil E) (t : ℂ) : (A.compress hR).op t = compressL hR (A.op t) := by
  simp only [StreamPencil.op, StreamPencil.compress, map_add, map_smul]

theorem compressL_proj (T : E →L[ℂ] E) {y : E} (hy : R y = -y) :
    compressL hR T (proj hR y) = proj hR (T y) :=
  Subtype.ext (by rw [coe_compressL, coe_proj_of_odd hR hy, coe_proj])

theorem compressL_proj_comm {T : E →L[ℂ] E} (hT : ∀ x, R (T x) = T (R x)) (y : E) :
    compressL hR T (proj hR y) = proj hR (T y) := by
  refine Subtype.ext ?_
  rw [coe_compressL, coe_proj, coe_proj]
  have h : T (po R y) = po R (T y) := by simp only [po, map_smul, map_sub, hT]
  rw [h, po_of_odd ((mem_odd R).1 (po_mem hR _))]

theorem adjoint_compressL (T : E →L[ℂ] E) :
    ContinuousLinearMap.adjoint (compressL hR T) = compressL hR (ContinuousLinearMap.adjoint T) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [← inner_conj_symm, inner_compressL, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm,
    inner_compressL]

theorem norm_coe_proj_of_odd {x : E} (hx : R x = -x) : ‖proj hR x‖ = ‖x‖ := by
  rw [Submodule.coe_norm, coe_proj_of_odd hR hx]

theorem remainders_sector {Feature : Type} [NormedAddCommGroup Feature] [InnerProductSpace ℂ Feature]
    [CompleteSpace Feature] {em : E →ₗᵢ[ℂ] Feature} {rT : ℕ → ℕ → Feature}
    (hoddF : ∀ l ∈ J, ∀ z ∈ closedBall (l:ℂ) 0.014, OddData R (F l z))
    (remainders : ∀ l ∈ J, ∀ z ∈ closedBall (l:ℂ) 0.014,
        let A := F l z
        let s := (z - (LC:ℂ)) / (H0:ℂ)
        ∀ S G : ℝ, ‖s‖ ≤ S → S ≤ 0.6251 →
        (G = 0.00000001437 ∨ (l ∈ Icc 23.463916 23.464021 ∧ G = tightG)) →
        ∀ D ≤ (1:ℝ), ∀ t : ℂ, ‖t‖ ≤ D →
        let L := A.op t
        let U := A.U t
        let Z := A.Z (star t)
        let h := z - (LC:ℂ)
        (∃ (K : E →L[ℂ] E) (a b c : E), (∀ x, ‖K x‖ ≤ ‖x‖) ∧
          L U - ∑ i ∈ Finset.range 13, monoC s t i • stressRep em rT 0 i = a + b + c +
            ((LC:ℂ) / ((LC:ℂ) + h) - (1 - h/(LC:ℂ) + (h/(LC:ℂ))^2)) • K U ∧
          ‖a‖ ≤ LC * G * weight 0 ∧ ‖b‖ ≤ outer * weight 6 ∧ ‖c‖ ≤ nonlinear S * weight 4 ∧
          ‖inner ℂ Z a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ Z b‖ ≤ outer * weight 8 ∧
          ‖inner ℂ Z c‖ ≤ nonlinear S * weight 3) ∧
        (∃ (K : E →L[ℂ] E) (a b c : E), (∀ x, ‖K x‖ ≤ ‖x‖) ∧
          ContinuousLinearMap.adjoint L Z -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep em rT 1 i = a + b + c +
            ((LC:ℂ) / ((LC:ℂ) + star h) - (1 - star h/(LC:ℂ) + (star h/(LC:ℂ))^2)) • K Z ∧
          ‖a‖ ≤ LC * G * weight 1/0.186 ∧ ‖b‖ ≤ outer * weight 7/0.186 ∧
          ‖c‖ ≤ nonlinear S * ‖Z‖/0.186 ∧
          ‖inner ℂ U a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ U b‖ ≤ outer * weight 8 ∧
          ‖inner ℂ U c‖ ≤ nonlinear S * weight 3)) :
    ∀ l ∈ J, ∀ z ∈ closedBall (l:ℂ) 0.014,
        let A := (frozenS hR F l z)
        let s := (z - (LC:ℂ)) / (H0:ℂ)
        ∀ S G : ℝ, ‖s‖ ≤ S → S ≤ 0.6251 →
        (G = 0.00000001437 ∨ (l ∈ Icc 23.463916 23.464021 ∧ G = tightG)) →
        ∀ D ≤ (1:ℝ), ∀ t : ℂ, ‖t‖ ≤ D →
        let L := A.op t
        let U := A.U t
        let Z := A.Z (star t)
        let h := z - (LC:ℂ)
        (∃ (K : odd R →L[ℂ] odd R) (a b c : odd R), (∀ x, ‖K x‖ ≤ ‖x‖) ∧
          L U - ∑ i ∈ Finset.range 13, monoC s t i • stressRep (emS em) rT 0 i = a + b + c +
            ((LC:ℂ) / ((LC:ℂ) + h) - (1 - h/(LC:ℂ) + (h/(LC:ℂ))^2)) • K U ∧
          ‖a‖ ≤ LC * G * weight 0 ∧ ‖b‖ ≤ outer * weight 6 ∧ ‖c‖ ≤ nonlinear S * weight 4 ∧
          ‖inner ℂ Z a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ Z b‖ ≤ outer * weight 8 ∧
          ‖inner ℂ Z c‖ ≤ nonlinear S * weight 3) ∧
        (∃ (K : odd R →L[ℂ] odd R) (a b c : odd R), (∀ x, ‖K x‖ ≤ ‖x‖) ∧
          ContinuousLinearMap.adjoint L Z -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep (emS em) rT 1 i = a + b + c +
            ((LC:ℂ) / ((LC:ℂ) + star h) - (1 - star h/(LC:ℂ) + (star h/(LC:ℂ))^2)) • K Z ∧
          ‖a‖ ≤ LC * G * weight 1/0.186 ∧ ‖b‖ ≤ outer * weight 7/0.186 ∧
          ‖c‖ ≤ nonlinear S * ‖Z‖/0.186 ∧
          ‖inner ℂ U a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ U b‖ ≤ outer * weight 8 ∧
          ‖inner ℂ U c‖ ≤ nonlinear S * weight 3) := by
  intro l hl z hz
  have hO := hoddF l hl z hz
  have h := remainders l hl z hz
  dsimp only at h ⊢
  intro S G hs hS hG D hD t ht
  obtain ⟨⟨K, a, b, c, hK, he, ha, hb, hc, hZa, hZb, hZc⟩,
    ⟨K', a', b', c', hK', he', ha', hb', hc', hUa, hUb, hUc⟩⟩ := h S G hs hS hG D hD t ht
  have eZ : (((F l z).compress hR).Z (star t) : E) = (F l z).Z (star t) := coe_proj_of_odd hR (hO.Z _)
  have eU : (((F l z).compress hR).U t : E) = (F l z).U t := coe_proj_of_odd hR (hO.U _)
  refine ⟨⟨compressL hR K, proj hR a, proj hR b, proj hR c,
      fun x => (norm_compressL_apply_le hR K x).trans (hK x), ?_,
      (norm_proj_le hR a).trans ha, (norm_proj_le hR b).trans hb, (norm_proj_le hR c).trans hc,
      by rw [inner_proj, eZ]; exact hZa, by rw [inner_proj, eZ]; exact hZb,
      by rw [inner_proj, eZ]; exact hZc⟩,
    ⟨compressL hR K', proj hR a', proj hR b', proj hR c',
      fun x => (norm_compressL_apply_le hR K' x).trans (hK' x), ?_,
      (norm_proj_le hR a').trans ha', (norm_proj_le hR b').trans hb',
      (norm_proj_le hR c').trans (by rw [Submodule.coe_norm, eZ]; exact hc'),
      by rw [inner_proj, eU]; exact hUa, by rw [inner_proj, eU]; exact hUb,
      by rw [inner_proj, eU]; exact hUc⟩⟩
  · rw [op_compress, compress_U, compressL_proj hR _ (hO.U t), compressL_proj hR _ (hO.U t)]
    have := congrArg (proj hR) he
    simpa only [map_sub, map_add, map_sum, map_smul, stressRep_emS hR] using this
  · rw [op_compress, adjoint_compressL, compress_Z, compressL_proj hR _ (hO.Z _),
      compressL_proj hR _ (hO.Z _)]
    have := congrArg (proj hR) he'
    simpa only [map_sub, map_add, map_sum, map_smul, stressRep_emS hR] using this

theorem patch_vector_proj (v : ℕ → E) (s t : ℂ) (e : E) :
    Patch.vector (fun i => proj hR (v i)) s t (proj hR e) = proj hR (Patch.vector v s t e) := by
  simp only [Patch.vector, map_add, map_sum, map_smul]

theorem patch_sector (hodd : ∀ l ∈ I, OddData R (P l)) {C₀ : ℕ → ℕ → E}
    (hC : ∀ l j, R (C₀ l j) = -C₀ l j) (scaleP scaleZ : ℝ → ℂ)
    (patch : ∀ l ∈ Ioo (23.463916 : ℝ) 23.464021, (tracked (movingScalar P) l).re = 0 →
      ∀ (p : Patch) (k : ℕ) (S T : ℝ),
      let A := P l
      let t := selected A.scalar
      ‖t‖ ≤ T →
      ((k = 1 ∧ p = verifiedPatchW ∧ S = 0.028 ∧ T = 0.00402) ∨
       (l ∈ Ioo 23.4639607 23.4639762 ∧ S = 0.026 ∧ T = 0.000597 ∧
       ((k = 0 ∧ p = verifiedPatchU) ∨ (k = 1 ∧ p = verifiedPatchZ)))) →
      let L := if k = 0 then A.op t else ContinuousLinearMap.adjoint (A.op t)
      let s : ℂ := scaled l
      let t' := if k = 0 then t else star t
      ∃ (κ : ℂ) (v r : ℕ → E) (e c m f j : E),
        (∀ i, i < 6 → ‖v i‖ ≤ p.trialNorm i) ∧
        (∀ i ∈ Finset.range 13, ‖r i‖ ≤ p.stressNorm i) ∧
        ‖κ • (v 0 + (pairS:ℂ) • v 1 + (pairS:ℂ)^2 • v 3) - compTrial (C₀ k)‖ ≤ p.distance ∧
        ‖κ‖ ≤ p.scale ∧ ‖e‖ ≤ p.diff ∧
        L (Patch.vector v s t' e) =
          (c + m + ∑ i ∈ (Finset.range 13).erase 0, monoC s t' i • r i) + f + j ∧
        ‖c‖ ≤ p.constantStress ∧ ‖m‖ ≤ p.extra S T ∧ ‖f‖ ≤ p.flow ∧ ‖j‖ ≤ p.join ∧
        (S = 0.026 → inner ℂ (if k = 0 then A.u else A.z)
          (κ • Patch.vector v s t' e - (if k = 0 then modeP (P l) (scaleP l) else modeZ (P l) (scaleZ l))) = 0)) :
    ∀ l ∈ Ioo (23.463916 : ℝ) 23.464021, (tracked (movingScalar (realS hR P)) l).re = 0 →
      ∀ (p : Patch) (k : ℕ) (S T : ℝ),
      let A := realS hR P l
      let t := selected A.scalar
      ‖t‖ ≤ T →
      ((k = 1 ∧ p = verifiedPatchW ∧ S = 0.028 ∧ T = 0.00402) ∨
       (l ∈ Ioo 23.4639607 23.4639762 ∧ S = 0.026 ∧ T = 0.000597 ∧
       ((k = 0 ∧ p = verifiedPatchU) ∨ (k = 1 ∧ p = verifiedPatchZ)))) →
      let L := if k = 0 then A.op t else ContinuousLinearMap.adjoint (A.op t)
      let s : ℂ := scaled l
      let t' := if k = 0 then t else star t
      ∃ (κ : ℂ) (v r : ℕ → odd R) (e c m f j : odd R),
        (∀ i, i < 6 → ‖v i‖ ≤ p.trialNorm i) ∧
        (∀ i ∈ Finset.range 13, ‖r i‖ ≤ p.stressNorm i) ∧
        ‖κ • (v 0 + (pairS:ℂ) • v 1 + (pairS:ℂ)^2 • v 3) - compTrial (colS hR C₀ k)‖ ≤ p.distance ∧
        ‖κ‖ ≤ p.scale ∧ ‖e‖ ≤ p.diff ∧
        L (Patch.vector v s t' e) =
          (c + m + ∑ i ∈ (Finset.range 13).erase 0, monoC s t' i • r i) + f + j ∧
        ‖c‖ ≤ p.constantStress ∧ ‖m‖ ≤ p.extra S T ∧ ‖f‖ ≤ p.flow ∧ ‖j‖ ≤ p.join ∧
        (S = 0.026 → inner ℂ (if k = 0 then A.u else A.z)
          (κ • Patch.vector v s t' e - (if k = 0 then modeP (realS hR P l) (scaleP l) else modeZ (realS hR P l) (scaleZ l))) = 0) := by
  intro l hl hre p k S T
  have hlI : l ∈ I := J_sub_I ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hO := hodd l hlI
  rw [tracked_realS hR hodd hlI] at hre
  have h := patch l hl hre p k S T
  dsimp only at h ⊢
  rw [selected_realS hR hO]
  intro ht hcase
  obtain ⟨κ, v, r, e, c, m, f, j, hv, hr, hd, hκ, he, heq, hc, hm, hf, hj, hlast⟩ := h ht hcase
  have hL : (if k = 0 then (realS hR P l).op (selected (P l).scalar) else
      ContinuousLinearMap.adjoint ((realS hR P l).op (selected (P l).scalar))) =
      compressL hR (if k = 0 then (P l).op (selected (P l).scalar) else
        ContinuousLinearMap.adjoint ((P l).op (selected (P l).scalar))) := by
    split_ifs <;> simp only [op_compress, adjoint_compressL]
  have hT : ∀ x, R ((if k = 0 then (P l).op (selected (P l).scalar) else
      ContinuousLinearMap.adjoint ((P l).op (selected (P l).scalar))) x) =
      (if k = 0 then (P l).op (selected (P l).scalar) else
        ContinuousLinearMap.adjoint ((P l).op (selected (P l).scalar))) (R x) := by
    split_ifs
    · exact StreamPencil.op_comm hO _
    · exact R_adjoint hO.invol (StreamPencil.op_comm hO _)
  refine ⟨κ, fun i => proj hR (v i), fun i => proj hR (r i), proj hR e, proj hR c, proj hR m,
    proj hR f, proj hR j, fun i hi => (norm_proj_le hR _).trans (hv i hi),
    fun i hi => (norm_proj_le hR _).trans (hr i hi), ?_, hκ, (norm_proj_le hR _).trans he, ?_,
    (norm_proj_le hR _).trans hc, (norm_proj_le hR _).trans hm, (norm_proj_le hR _).trans hf,
    (norm_proj_le hR _).trans hj, ?_⟩
  · rw [compTrial_colS]
    refine le_trans (le_of_eq ?_) ((norm_proj_le hR _).trans hd)
    simp only [map_sub, map_add, map_smul]
  · rw [hL, patch_vector_proj, compressL_proj_comm hR hT, heq]
    simp only [map_sub, map_add, map_sum, map_smul]
  · intro hS
    have e1 : (κ • Patch.vector (fun i => proj hR (v i)) (scaled l)
        (if k = 0 then selected (P l).scalar else star (selected (P l).scalar)) (proj hR e) -
        (if k = 0 then modeP (realS hR P l) (scaleP l) else modeZ (realS hR P l) (scaleZ l))) =
        proj hR (κ • Patch.vector v (scaled l)
        (if k = 0 then selected (P l).scalar else star (selected (P l).scalar)) e -
        (if k = 0 then modeP (P l) (scaleP l) else modeZ (P l) (scaleZ l))) := by
      refine Subtype.ext ?_
      rw [patch_vector_proj, map_sub, map_smul]
      simp only [Submodule.coe_sub, Submodule.coe_smul]
      congr 1
      have hm0 : R (modeP (P l) (scaleP l)) = -modeP (P l) (scaleP l) := by
        rw [← modeP_realS hR hO]; exact (mem_odd R).1 (Subtype.prop _)
      have hm1 : R (modeZ (P l) (scaleZ l)) = -modeZ (P l) (scaleZ l) := by
        rw [← modeZ_realS hR hO]; exact (mem_odd R).1 (Subtype.prop _)
      split_ifs
      · rw [modeP_realS hR hO, coe_proj_of_odd hR hm0]
      · rw [modeZ_realS hR hO, coe_proj_of_odd hR hm1]
    rw [e1, inner_proj]
    have e2 : (((if k = 0 then (realS hR P l).u else (realS hR P l).z) : odd R) : E) =
        (if k = 0 then (P l).u else (P l).z) := by
      split_ifs
      · exact coe_proj_of_odd hR hO.u
      · exact coe_proj_of_odd hR hO.z
    rw [e2]
    exact hlast hS

end Sector

#print axioms Sector.remainders_sector
#print axioms Sector.patch_sector
#print axioms Sector.variation_sector
#print axioms Sector.speed_sector
#print axioms Sector.hJet_sector
#print axioms Sector.hMass_sector
#print axioms Sector.hCompression_sector
#print axioms Sector.crossing_realS

end Karman.Wake
