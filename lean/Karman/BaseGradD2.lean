import Karman.BaseGradLip
import Karman.BaseTame2
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # ∇Ψ is Lipschitz on the disc of radius e^{ξL}: the second-derivative bound `hD2`

`notes/lean/basestream-c1-done.md`, step 2 of `notes/lean/rep-cartesian-plan.md`. Off the seams, near a point u
with 1 < r ≤ e^{ξL} and u₂ ≠ 0, Ψ = ±G ∘ χ, where G(ξ, θ) = e^ξ sin θ + p(ξ, θ) is `Tame2 ξL` (value, first and
second derivatives bounded off finitely many lines of the strip, ξ ≤ ξL) and χ is one of two rotated polar charts:
χ₊ = (log r, arg(−i z) + π/2) for u₂ > 0 and χ₋ = (log r, π/2 − arg(i z)) for u₂ < 0. Each chart is smooth on an
open set containing the compact half annulus {1 ≤ r ≤ e^{ξL}, ±u₂ ≥ 0}, so its first two derivatives are bounded
there by compactness; the Faà di Bruno bound (`norm_iteratedFDerivWithin_comp_le`) gives ‖D²Ψ‖ ≤ 2·C·D².
Designs compared (ledger): (i) rejected, explicit formulas for D²(log r, arg z) and a hand-written second-order
chain rule; (ii) adopted, compactness for the chart bounds and Mathlib's composition bound.
-/

noncomputable section
namespace Karman.Wake.BaseStream
open Set Filter Real Karman.Wake.Stress Karman.Wake.BaseBound
open scoped Topology

/-- G(ξ, θ) = e^ξ sin θ + p(ξ, θ). -/
def Gs (l : ℝ) (q : ℝ × ℝ) : ℝ := Real.exp q.1 * Real.sin q.2 + Stress.pm l q

/-- The matched stream is `Tame2 ξL` (the term inside `Base.matchedTame2`). -/
lemma pm_tame2 (l : ℝ) : Tame2 TrialStream.ξL (Stress.pm l) :=
  ((((Tame2.const _ 1).sub (Base.blend_tame2 TrialStream.ξL)).mul (Base.interior_tame2 _ l)).add
    ((Base.blend_tame2 TrialStream.ξL).mul (Tame2.of_contDiff (Base.contDiff_exterior l)))).congr
    fun _ _ => rfl

lemma Gs_tame2 (l : ℝ) : Tame2 TrialStream.ξL (Gs l) :=
  ((Tame2.of_contDiff ((Real.contDiff_exp.comp contDiff_fst).mul
    (Real.contDiff_sin.comp contDiff_snd))).add (pm_tame2 l)).congr fun _ _ => rfl

/-! ## Rotated polar charts -/

/-- χ₊ = (log r, arg(−i z) + π/2), smooth off the negative imaginary axis. -/
def χu (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)), Complex.arg (-Complex.I * zc x) + π / 2)
/-- χ₋ = (log r, π/2 − arg(i z)), smooth off the positive imaginary axis. -/
def χd (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)), π / 2 - Complex.arg (Complex.I * zc x))

lemma logr_contDiffAt2 {x : ℝ × ℝ} (hr : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) :
    ContDiffAt ℝ 2 (fun x : ℝ × ℝ => Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) x :=
  (Real.contDiffAt_log.2 hr.ne').comp x
    (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt (Real.sqrt_pos.1 hr).ne')

lemma argc_contDiffAt (c : ℂ) {x : ℝ × ℝ} (hx : c * zc x ∈ Complex.slitPlane) :
    ContDiffAt ℝ 2 (fun x => Complex.arg (c * zc x)) x := by
  have e : (fun x => Complex.arg (c * zc x)) = fun x => Complex.imCLM (Complex.log (c * zc x)) :=
    funext fun x => by rw [Complex.imCLM_apply, Complex.log_im]
  rw [e]
  exact Complex.imCLM.contDiff.contDiffAt.comp x
    (((Complex.contDiffAt_log hx).restrict_scalars ℝ).comp x
      ((contDiff_const.mul zc.contDiff).contDiffAt))

lemma radius_pos_of {x : ℝ × ℝ} (h : 1 / 2 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) :
    0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by linarith

/-- The open set of χ₊. -/
def Uu : Set (ℝ × ℝ) := {x | 1 / 2 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2)} ∩
  {x | -Complex.I * zc x ∈ Complex.slitPlane}
/-- The open set of χ₋. -/
def Ud : Set (ℝ × ℝ) := {x | 1 / 2 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2)} ∩
  {x | Complex.I * zc x ∈ Complex.slitPlane}

lemma isOpen_Uu : IsOpen Uu :=
  (isOpen_lt continuous_const radius_continuous).inter
    (Complex.isOpen_slitPlane.preimage (continuous_const.mul zc.continuous))

lemma isOpen_Ud : IsOpen Ud :=
  (isOpen_lt continuous_const radius_continuous).inter
    (Complex.isOpen_slitPlane.preimage (continuous_const.mul zc.continuous))

lemma χu_contDiffOn : ContDiffOn ℝ 2 χu Uu := fun x hx =>
  ((logr_contDiffAt2 (radius_pos_of hx.1)).prodMk
    ((argc_contDiffAt (-Complex.I) hx.2).add contDiffAt_const)).contDiffWithinAt

lemma χd_contDiffOn : ContDiffOn ℝ 2 χd Ud := fun x hx =>
  ((logr_contDiffAt2 (radius_pos_of hx.1)).prodMk
    (contDiffAt_const.sub (argc_contDiffAt Complex.I hx.2))).contDiffWithinAt

/-- The closed half annuli 1 ≤ r ≤ ρ, u₂ ≥ 0 (`up`) and u₂ ≤ 0 (`down`). -/
def Ku (ρ : ℝ) : Set (ℝ × ℝ) :=
  {x | 1 ≤ Real.sqrt (x.1 ^ 2 + x.2 ^ 2)} ∩ (Seam.disc ρ ∩ {x | 0 ≤ x.2})
def Kd (ρ : ℝ) : Set (ℝ × ℝ) :=
  {x | 1 ≤ Real.sqrt (x.1 ^ 2 + x.2 ^ 2)} ∩ (Seam.disc ρ ∩ {x | x.2 ≤ 0})

lemma isBounded_disc (ρ : ℝ) : Bornology.IsBounded (Seam.disc ρ) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := ρ)).subset fun x hx => ?_
  have hx' : Real.sqrt (x.1 ^ 2 + x.2 ^ 2) ≤ ρ := hx
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le ((Real.abs_le_sqrt (by nlinarith [sq_nonneg x.2])).trans hx')
    ((Real.abs_le_sqrt (by nlinarith [sq_nonneg x.1])).trans hx')

lemma isClosed_disc (ρ : ℝ) : IsClosed (Seam.disc ρ) :=
  isClosed_le radius_continuous continuous_const

lemma isCompact_Ku (ρ : ℝ) : IsCompact (Ku ρ) :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const radius_continuous).inter
      ((isClosed_disc ρ).inter (isClosed_le continuous_const continuous_snd)))
    ((isBounded_disc ρ).subset fun _ hx => hx.2.1)

lemma isCompact_Kd (ρ : ℝ) : IsCompact (Kd ρ) :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const radius_continuous).inter
      ((isClosed_disc ρ).inter (isClosed_le continuous_snd continuous_const)))
    ((isBounded_disc ρ).subset fun _ hx => hx.2.1)

lemma fst_ne_of {x : ℝ × ℝ} (h1 : 1 ≤ Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) (h2 : x.2 = 0) : x.1 ≠ 0 := by
  intro h; rw [h, h2] at h1; norm_num at h1

lemma Ku_sub (ρ : ℝ) : Ku ρ ⊆ Uu := fun x hx => by
  have h1 : 1 ≤ Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := hx.1
  have h2 : 0 ≤ x.2 := hx.2.2
  refine ⟨show (1 : ℝ) / 2 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2) by linarith, ?_⟩
  show -Complex.I * zc x ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  have hre : (-Complex.I * zc x).re = x.2 := by simp [Complex.mul_re, zc_re, zc_im]
  have him : (-Complex.I * zc x).im = -x.1 := by simp [Complex.mul_im, zc_re, zc_im]
  rw [hre, him]
  rcases h2.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr (neg_ne_zero.2 (fst_ne_of h1 h.symm))

lemma Kd_sub (ρ : ℝ) : Kd ρ ⊆ Ud := fun x hx => by
  have h1 : 1 ≤ Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := hx.1
  have h2 : x.2 ≤ 0 := hx.2.2
  refine ⟨show (1 : ℝ) / 2 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2) by linarith, ?_⟩
  show Complex.I * zc x ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  have hre : (Complex.I * zc x).re = -x.2 := by simp [Complex.mul_re, zc_re, zc_im]
  have him : (Complex.I * zc x).im = x.1 := by simp [Complex.mul_im, zc_re, zc_im]
  rw [hre, him]
  rcases h2.lt_or_eq with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (fst_ne_of h1 h)

/-! ## Two generic bounds -/

/-- A chart C² on an open set has its first two derivatives bounded on a compact subset, by D and D². -/
lemma chart_bound {χ : ℝ × ℝ → ℝ × ℝ} {U Kc : Set (ℝ × ℝ)} (hU : IsOpen U) (hχ : ContDiffOn ℝ 2 χ U)
    (hK : IsCompact Kc) (hKU : Kc ⊆ U) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ Kc, ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i χ x‖ ≤ D ^ i := by
  have hc : ∀ i : ℕ, i ≤ 2 → ∃ B, ∀ x ∈ Kc, ‖iteratedFDeriv ℝ i χ x‖ ≤ B := by
    intro i hi
    have h1 : ContinuousOn (iteratedFDeriv ℝ i χ) U :=
      (hχ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hU.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen i hU).symm
    exact hK.exists_bound_of_continuousOn (h1.mono hKU)
  obtain ⟨B1, hB1⟩ := hc 1 (by norm_num)
  obtain ⟨B2, hB2⟩ := hc 2 le_rfl
  have hD1 : (1 : ℝ) ≤ max 1 (max B1 B2) := le_max_left _ _
  refine ⟨max 1 (max B1 B2), hD1, fun x hx i h1 h2 => ?_⟩
  interval_cases i
  · rw [pow_one]; exact (hB1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · calc ‖iteratedFDeriv ℝ 2 χ x‖ ≤ B2 := hB2 x hx
      _ ≤ max 1 (max B1 B2) := (le_max_right _ _).trans (le_max_right _ _)
      _ ≤ max 1 (max B1 B2) ^ 2 := by nlinarith

/-- Faà di Bruno at order 2, at a point, for G C² on an open V and χ C² on an open U. -/
lemma d2_comp {G : ℝ × ℝ → ℝ} {χ : ℝ × ℝ → ℝ × ℝ} {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hG : ContDiffOn ℝ 2 G V) (hχ : ContDiffOn ℝ 2 χ U) {u : ℝ × ℝ} (hu : u ∈ U) (hχu : χ u ∈ V)
    {C D : ℝ} (hC : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i G (χ u)‖ ≤ C)
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i χ u‖ ≤ D ^ i) :
    ContDiffAt ℝ 2 (G ∘ χ) u ∧ ‖iteratedFDeriv ℝ 2 (G ∘ χ) u‖ ≤ 2 * C * D ^ 2 := by
  have hW : IsOpen (U ∩ χ ⁻¹' V) := hχ.continuousOn.isOpen_inter_preimage hU hV
  have huW : u ∈ U ∩ χ ⁻¹' V := ⟨hu, hχu⟩
  have key := norm_iteratedFDerivWithin_comp_le (n := 2) hG (hχ.mono inter_subset_left)
    le_rfl hV.uniqueDiffOn hW.uniqueDiffOn (fun _ hx => hx.2) huW (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hV hχu]; exact hC i hi)
    (fun i h1 h2 => by rw [iteratedFDerivWithin_of_isOpen i hW huW]; exact hD i h1 h2)
  rw [iteratedFDerivWithin_of_isOpen 2 hW huW] at key
  refine ⟨(hG.contDiffAt (hV.mem_nhds hχu)).comp u (hχ.contDiffAt (hU.mem_nhds hu)), ?_⟩
  have h2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h2] at key
  exact key

/-- Twice differentiable with a bound, from a germ. -/
lemma d2_of_germ {Ψ F : ℝ × ℝ → ℝ} {u : ℝ × ℝ} (h : Ψ =ᶠ[𝓝 u] F) (hF : ContDiffAt ℝ 2 F u) {L : ℝ}
    (hL : ‖iteratedFDeriv ℝ 2 F u‖ ≤ L) :
    DifferentiableAt ℝ (fderiv ℝ Ψ) u ∧ ‖fderiv ℝ (fderiv ℝ Ψ) u‖ ≤ L := by
  have h1 : fderiv ℝ Ψ =ᶠ[𝓝 u] fderiv ℝ F := h.fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ F) u :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨hd.congr_of_eventuallyEq h1, ?_⟩
  rw [h1.fderiv_eq, norm_fderiv_fderiv_eq]
  exact hL

/-! ## Ψ in the rotated charts -/

lemma arg_rot_up {z : ℂ} (hz : z ≠ 0) (h : -(π / 2) < Complex.arg z) :
    Complex.arg (-Complex.I * z) = -(π / 2) + Complex.arg z := by
  have h1 := Complex.arg_mul_coe_angle (neg_ne_zero.2 Complex.I_ne_zero) hz
  rw [Complex.arg_neg_I, ← Real.Angle.coe_add] at h1
  rw [← Complex.arg_coe_angle_toReal_eq_arg, h1, Real.Angle.toReal_coe_eq_self_iff]
  constructor <;> linarith [Complex.arg_le_pi z, Real.pi_pos]

lemma arg_rot_down {z : ℂ} (hz : z ≠ 0) (h : Complex.arg z ≤ π / 2) :
    Complex.arg (Complex.I * z) = π / 2 + Complex.arg z := by
  have h1 := Complex.arg_mul_coe_angle Complex.I_ne_zero hz
  rw [Complex.arg_I, ← Real.Angle.coe_add] at h1
  rw [← Complex.arg_coe_angle_toReal_eq_arg, h1, Real.Angle.toReal_coe_eq_self_iff]
  constructor <;> linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

lemma zc_ne {y : ℝ × ℝ} (h : y.2 ≠ 0) : zc y ≠ 0 := fun hz => by
  have := zc_im y; rw [hz, Complex.zero_im] at this; exact h this.symm

lemma stream_up (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (l : ℝ) {y : ℝ × ℝ} (hr : 1 < Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) (hy : 0 < y.2) :
    baseStream l y = Gs l (χu y) := by
  rw [stream_eq₁ hA l y]
  have hθ0 : 0 < Complex.arg (zc y) :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by rw [zc_im]; exact hy.le)) fun h => by
      have := (Complex.arg_eq_zero_iff.1 h.symm).2; rw [zc_im] at this; linarith
  have harg : Complex.arg (-Complex.I * zc y) + π / 2 = Complex.arg (zc y) := by
    rw [arg_rot_up (zc_ne hy.ne') (by linarith [Real.pi_pos])]; ring
  have hξ : 0 < Real.log (Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) := Real.log_pos hr
  show wallExt (K₁ l) (φ₁ y) = Gs l (χu y)
  simp only [wallExt, φ₁, χu, if_neg (not_le.2 hξ), K₁, oddExt, if_neg (not_le.2 hθ0), harg, Gs]
  rfl

lemma stream_down (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (l : ℝ) {y : ℝ × ℝ} (hr : 1 < Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) (hy : y.2 < 0) :
    baseStream l y = -Gs l (χd y) := by
  rw [stream_eq₁ hA l y]
  have hθ0 : Complex.arg (zc y) < 0 := Complex.arg_neg_iff.2 (by rw [zc_im]; exact hy)
  have harg : π / 2 - Complex.arg (Complex.I * zc y) = -Complex.arg (zc y) := by
    rw [arg_rot_down (zc_ne hy.ne) (by linarith [Real.pi_pos])]; ring
  have hξ : 0 < Real.log (Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) := Real.log_pos hr
  show wallExt (K₁ l) (φ₁ y) = -Gs l (χd y)
  simp only [wallExt, φ₁, χd, if_neg (not_le.2 hξ), K₁, oddExt, if_pos hθ0.le, harg, Gs, Real.sin_neg]
  simp only [pm, Stress.pm]
  ring

/-! ## The bound and the Lipschitz theorem -/

lemma lineF_arg (b : ℝ) (u : ℝ × ℝ) (hb : b = Complex.arg (zc u)) : Seam.lineF b u = 0 := by
  have h1 := Complex.norm_mul_cos_arg (zc u)
  have h2 := Complex.norm_mul_sin_arg (zc u)
  rw [zc_re] at h1; rw [zc_im] at h2
  simp only [Seam.lineF, hb, ← h1, ← h2]
  ring

/-- **The second-derivative bound off the seams** (`hD2` of `baseGrad_lipschitzOn_disc`), with explicit seams. -/
theorem baseStream_d2 (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (l : ℝ) : ∃ (L : NNReal) (R A : Finset ℝ),
    ∀ u ∈ Seam.disc (Real.exp TrialStream.ξL), Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R →
      (∀ b ∈ A, Seam.lineF b u ≠ 0) →
      DifferentiableAt ℝ (fderiv ℝ (baseStream l)) u ∧
        ‖fderiv ℝ (fderiv ℝ (baseStream l)) u‖ ≤ L := by
  obtain ⟨K, T, C, hC0, hG⟩ := Gs_tame2 l
  set ρ := Real.exp TrialStream.ξL
  obtain ⟨Du, hDu1, hDu⟩ := chart_bound isOpen_Uu χu_contDiffOn (isCompact_Ku ρ) (Ku_sub ρ)
  obtain ⟨Dd, hDd1, hDd⟩ := chart_bound isOpen_Ud χd_contDiffOn (isCompact_Kd ρ) (Kd_sub ρ)
  set D := max Du Dd
  have hL0 : 0 ≤ 2 * C * D ^ 2 := by positivity
  set V : Set (ℝ × ℝ) := strip ∩ ((Prod.fst ⁻¹' (↑K : Set ℝ)ᶜ) ∩ (Prod.snd ⁻¹' (↑T : Set ℝ)ᶜ))
  have hV : IsOpen V := isOpen_strip.inter
    ((K.isClosed.isOpen_compl.preimage continuous_fst).inter
      (T.isClosed.isOpen_compl.preimage continuous_snd))
  have hGV : ContDiffOn ℝ 2 (Gs l) V := fun q hq => (hG q hq.1 hq.2.1 hq.2.2).1.contDiffWithinAt
  refine ⟨⟨2 * C * D ^ 2, hL0⟩, insert 1 (K.image Real.exp), insert 0 (T ∪ T.image Neg.neg), ?_⟩
  intro u hu hR hA'
  have hu' : Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ≤ ρ := hu
  set r := Real.sqrt (u.1 ^ 2 + u.2 ^ 2) with hr_def
  have hr1 : r ≠ 1 := fun h => hR (Finset.mem_insert.2 (Or.inl h))
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · -- inside the disc Ψ is locally zero
    refine d2_of_germ (zero_near l hlt) contDiffAt_const ?_
    rw [iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0), Pi.zero_apply, norm_zero]
    exact hL0
  have hr0 : 0 < r := by linarith
  have hξ0 : 0 < Real.log r := Real.log_pos hgt
  have hξK : Real.log r ∉ K := fun h => hR (Finset.mem_insert.2 (Or.inr
    (Finset.mem_image.2 ⟨_, h, Real.exp_log hr0⟩)))
  have hξL : Real.log r ≤ TrialStream.ξL := (Real.log_le_iff_le_exp hr0).2 hu'
  have hu2 : u.2 ≠ 0 := by
    have := hA' 0 (Finset.mem_insert_self _ _)
    simp only [Seam.lineF, Real.sin_zero, Real.cos_zero] at this
    intro h; apply this; rw [h]; ring
  have hz : zc u ≠ 0 := zc_ne hu2
  have hnorm : ‖zc u‖ = r := zc_norm u
  rcases lt_or_gt_of_ne hu2 with hneg | hpos
  · -- lower half plane: Ψ = −G ∘ χ₋
    have hθ0 : Complex.arg (zc u) < 0 := Complex.arg_neg_iff.2 (by rw [zc_im]; exact hneg)
    have harg : π / 2 - Complex.arg (Complex.I * zc u) = -Complex.arg (zc u) := by
      rw [arg_rot_down hz (by linarith [Real.pi_pos])]; ring
    have hχ : χd u = (Real.log r, -Complex.arg (zc u)) := Prod.ext rfl (by simp only [χd, harg])
    have hT : -Complex.arg (zc u) ∉ T := fun h => hA' (Complex.arg (zc u))
      (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨_, h, neg_neg _⟩))) (lineF_arg _ u rfl)
    have hq : χd u ∈ V := by
      rw [hχ]
      exact ⟨⟨hξ0, by linarith, by linarith [Complex.neg_pi_lt_arg (zc u)]⟩, hξK, hT⟩
    have hb := hG (χd u) hq.1 hq.2.1 hq.2.2
    have hKd : u ∈ Kd ρ := ⟨hgt.le, hu, hneg.le⟩
    obtain ⟨hc, hbound⟩ := d2_comp isOpen_Ud hV hGV χd_contDiffOn (Kd_sub ρ hKd) hq
      (fun i hi => hb.2 (by rw [hχ]; exact hξL) i hi) (hDd u hKd)
    have hgerm : baseStream l =ᶠ[𝓝 u] -(Gs l ∘ χd) := by
      filter_upwards [(isOpen_lt continuous_const radius_continuous).mem_nhds hgt,
        (isOpen_lt continuous_snd continuous_const).mem_nhds hneg] with y hy1 hy2
      exact stream_down hA l hy1 hy2
    refine d2_of_germ hgerm hc.neg ?_
    rw [iteratedFDeriv_neg_apply, norm_neg]
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (by linarith) (le_max_right _ _) 2
  · -- upper half plane: Ψ = G ∘ χ₊
    have hθ0 : 0 ≤ Complex.arg (zc u) := Complex.arg_nonneg_iff.2 (by rw [zc_im]; exact hpos.le)
    have hθpos : 0 < Complex.arg (zc u) := lt_of_le_of_ne hθ0 fun h => by
      have := (Complex.arg_eq_zero_iff.1 h.symm).2; rw [zc_im] at this; linarith
    have hθπ : Complex.arg (zc u) < π :=
      Complex.arg_lt_pi_iff.2 (Or.inr (by rw [zc_im]; exact hpos.ne'))
    have harg : Complex.arg (-Complex.I * zc u) + π / 2 = Complex.arg (zc u) := by
      rw [arg_rot_up hz (by linarith [Real.pi_pos])]; ring
    have hχ : χu u = (Real.log r, Complex.arg (zc u)) := Prod.ext rfl (by simp only [χu, harg])
    have hT : Complex.arg (zc u) ∉ T := fun h => hA' (Complex.arg (zc u))
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)) (lineF_arg _ u rfl)
    have hq : χu u ∈ V := by
      rw [hχ]
      exact ⟨⟨hξ0, hθpos, hθπ⟩, hξK, hT⟩
    have hb := hG (χu u) hq.1 hq.2.1 hq.2.2
    have hKu : u ∈ Ku ρ := ⟨hgt.le, hu, hpos.le⟩
    obtain ⟨hc, hbound⟩ := d2_comp isOpen_Uu hV hGV χu_contDiffOn (Ku_sub ρ hKu) hq
      (fun i hi => hb.2 (by rw [hχ]; exact hξL) i hi) (hDu u hKu)
    have hgerm : baseStream l =ᶠ[𝓝 u] Gs l ∘ χu := by
      filter_upwards [(isOpen_lt continuous_const radius_continuous).mem_nhds hgt,
        (isOpen_lt continuous_const continuous_snd).mem_nhds hpos] with y hy1 hy2
      exact stream_up hA l hy1 hy2
    refine d2_of_germ hgerm hc (hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact pow_le_pow_left₀ (by linarith) (le_max_left _ _) 2

/-- **∇Ψ is Lipschitz on the closed Euclidean disc of radius e^{ξL}**, given the knot data. -/
theorem baseGrad_lipschitz (hR : Base.RadialKnotsData)
    (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (hW : Base.WallKnotData)
    (hX : Base.AxisKnotData) (l : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ (baseStream l)) (Seam.disc (Real.exp TrialStream.ξL)) := by
  obtain ⟨L, R, A, h⟩ := baseStream_d2 hA l
  exact ⟨L, baseGrad_lipschitzOn_disc hR hA hW hX l (Real.exp_pos _) R A h⟩

end Karman.Wake.BaseStream

#print axioms Karman.Wake.BaseStream.baseStream_d2
#print axioms Karman.Wake.BaseStream.baseGrad_lipschitz
