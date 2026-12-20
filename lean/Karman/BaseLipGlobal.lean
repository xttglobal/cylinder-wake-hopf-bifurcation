import Karman.BaseGradD2
import Karman.ExteriorGrowth
import Karman.BaseBound
import Karman.DriftStrain

/-! # ∇Ψ is bounded and Lipschitz on the whole plane; the centre transport field and §14.1

`notes/lean/base-lip-global-spec.md`. For every real l, Ψ = `baseStream l`:

1. `Gs_growth`: off finitely many lines of the strip, G(ξ, θ) = e^ξ sin θ + p is C² with
   ‖DⁿG(q)‖ ≤ C e^{ξ} (n ≤ 2). For ξ ≤ max(bx 167, bx 174) this is `Tame2` (compactness); beyond, the blend
   is 1 and G = e^ξ sin θ + exterior, which is `GW 1` (`Base.far_gw`).
2. `baseStream_d2_global`: the conclusion of `baseStream_d2` at every u ∈ ℝ². The rotated polar charts are
   homogeneous, χ(s y) = χ(y) + (log s, 0), so ‖Dⁱχ(u)‖ ≤ (D/r)ⁱ with D from the unit half circle
   (`scaled_bound`); Faà di Bruno gives ‖D²Ψ‖ ≤ 2·(C r)(D/r)² ≤ 2CD² and ‖DΨ‖ ≤ (C r)(D/r) = CD.
3. `baseGrad_lipschitz_global`: ∃ L, `LipschitzWith L (fderiv ℝ Ψ)` (`Seam.lipschitzOn_of_seams` on univ).
4. `baseGrad_bounded`: ∃ B, ∀ x, ‖fderiv ℝ Ψ x‖ ≤ B (Ψ is Lipschitz by the same lemma).
5. `centreField l = e₁ + baseFlow l` (= ∇^⊥Ψ, zero in the disc): measurable, bounded, Lipschitz, and
   ∂₀b₀ + ∂₁b₁ = 0 wherever fderiv Ψ is differentiable (symmetry of D²Ψ), hence a.e. by Rademacher.
6. `centre_drift_strain`: `drift_strain_lower` at κ = rotKappa 1, b = centreField LC, c = LC, with the transport
   operator rewritten as `baseTransport LC` (`baseTransport_eq_of_ae`).
-/

noncomputable section
namespace Karman.Wake.BaseStream
open Set Filter Real Karman.Wake.Stress Karman.Wake.BaseBound
open scoped Topology

/-! ## 1. The weighted second-order bound on the whole strip -/

/-- `Gs l` is `Tame2 R` for every R (the term of `Gs_tame2`, at R). -/
lemma Gs_tame2R (l R : ℝ) : Tame2 R (Gs l) :=
  ((Tame2.of_contDiff ((Real.contDiff_exp.comp contDiff_fst).mul
    (Real.contDiff_sin.comp contDiff_snd))).add
    (((((Tame2.const _ 1).sub (Base.blend_tame2 R)).mul (Base.interior_tame2 _ l)).add
    ((Base.blend_tame2 R).mul (Tame2.of_contDiff (Base.contDiff_exterior l)))).congr
    fun _ _ => rfl)).congr fun _ _ => rfl

/-- Beyond the blend, G = e^ξ sin θ + exterior. -/
lemma Gs_far (l : ℝ) {y : ℝ × ℝ} (hy : max (Base.bx 167) (Base.bx 174) < y.1) :
    Gs l y = Real.exp y.1 * Real.sin y.2 + Base.exterior l y.1 y.2 := by
  have h1 : Base.bx 167 < y.1 := lt_of_le_of_lt (le_max_left _ _) hy
  have h2 : Base.bx 174 ≤ y.1 := (lt_of_le_of_lt (le_max_right _ _) hy).le
  show Real.exp y.1 * Real.sin y.2 +
    ((1 - Base.rise (Base.bx 167) (Base.bx 174) y.1) * Base.interior l y.1 y.2 +
      Base.rise (Base.bx 167) (Base.bx 174) y.1 * Base.exterior l y.1 y.2) = _
  rw [Base.rise_high h1 h2]; ring

/-- **Statement 1.** Off finitely many lines of the strip, G is C² with ‖DⁿG(q)‖ ≤ C e^{ξ}, n ≤ 2. -/
theorem Gs_growth (l : ℝ) : ∃ (K T : Finset ℝ) (C : ℝ), 0 ≤ C ∧ ∀ q ∈ strip, q.1 ∉ K → q.2 ∉ T →
    ContDiffAt ℝ 2 (Gs l) q ∧ ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n (Gs l) q‖ ≤ C * Real.exp q.1 := by
  obtain ⟨K, T, C1, hC1, h1⟩ := Gs_tame2R l (max (Base.bx 167) (Base.bx 174))
  obtain ⟨cF, C2, hC2, h2⟩ := Base.far_gw l
  refine ⟨K, T, C1 + C2, add_nonneg hC1 hC2, fun q hq hK hT => ?_⟩
  have he : 1 ≤ Real.exp q.1 := Real.one_le_exp hq.1.le
  by_cases hR : q.1 ≤ max (Base.bx 167) (Base.bx 174)
  · obtain ⟨hc, hb⟩ := h1 q hq hK hT
    refine ⟨hc, fun n hn => ?_⟩
    calc ‖iteratedFDeriv ℝ n (Gs l) q‖ ≤ C1 := hb hR n hn
      _ ≤ C1 * Real.exp q.1 := le_mul_of_one_le_right hC1 he
      _ ≤ (C1 + C2) * Real.exp q.1 := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · have hev : Gs l =ᶠ[𝓝 q] fun y => Real.exp y.1 * Real.sin y.2 + Base.exterior l y.1 y.2 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (not_le.1 hR)] with y hy
      exact Gs_far l hy
    refine ⟨cF.contDiffAt.congr_of_eventuallyEq hev, fun n hn => ?_⟩
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
    have h := h2 q hq n hn
    rw [one_mul] at h
    calc _ ≤ C2 * Real.exp q.1 := h
      _ ≤ (C1 + C2) * Real.exp q.1 := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-! ## 2. Homogeneous charts -/

lemma rad_smul {s : ℝ} (hs : 0 ≤ s) (y : ℝ × ℝ) :
    Real.sqrt ((s • y).1 ^ 2 + (s • y).2 ^ 2) = s * Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (s * y.1) ^ 2 + (s * y.2) ^ 2 = s ^ 2 * (y.1 ^ 2 + y.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

lemma logr_smul {s : ℝ} (hs : 0 < s) {y : ℝ × ℝ} (hr : 0 < Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) :
    Real.log (Real.sqrt ((s • y).1 ^ 2 + (s • y).2 ^ 2)) =
      Real.log (Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) + Real.log s := by
  rw [rad_smul hs.le, Real.log_mul hs.ne' hr.ne']; ring

lemma zc_smul (s : ℝ) (y : ℝ × ℝ) : zc (s • y) = (s : ℂ) * zc y := by
  rw [map_smul, Complex.real_smul]

lemma χu_smul {s : ℝ} (hs : 0 < s) {y : ℝ × ℝ} (hr : 0 < Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) :
    χu (s • y) = χu y + (Real.log s, 0) := by
  refine Prod.ext ?_ ?_
  · show Real.log (Real.sqrt ((s • y).1 ^ 2 + (s • y).2 ^ 2)) =
      Real.log (Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) + Real.log s
    exact logr_smul hs hr
  · show Complex.arg (-Complex.I * zc (s • y)) + π / 2 = Complex.arg (-Complex.I * zc y) + π / 2 + 0
    rw [zc_smul, show -Complex.I * ((s : ℂ) * zc y) = (s : ℂ) * (-Complex.I * zc y) by ring,
      Complex.arg_real_mul _ hs, add_zero]

lemma χd_smul {s : ℝ} (hs : 0 < s) {y : ℝ × ℝ} (hr : 0 < Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) :
    χd (s • y) = χd y + (Real.log s, 0) := by
  refine Prod.ext ?_ ?_
  · show Real.log (Real.sqrt ((s • y).1 ^ 2 + (s • y).2 ^ 2)) =
      Real.log (Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) + Real.log s
    exact logr_smul hs hr
  · show π / 2 - Complex.arg (Complex.I * zc (s • y)) = π / 2 - Complex.arg (Complex.I * zc y) + 0
    rw [zc_smul, show Complex.I * ((s : ℂ) * zc y) = (s : ℂ) * (Complex.I * zc y) by ring,
      Complex.arg_real_mul _ hs, add_zero]

/-- A chart invariant under the dilation by s up to a constant has ‖Dⁱχ(u)‖ ≤ (D/s)ⁱ, D the bound at s⁻¹u. -/
lemma scaled_bound {χ : ℝ × ℝ → ℝ × ℝ} {U Kc : Set (ℝ × ℝ)} (hU : IsOpen U) (hχ : ContDiffOn ℝ 2 χ U)
    (hKU : Kc ⊆ U) {D : ℝ} (hD : ∀ x ∈ Kc, ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i χ x‖ ≤ D ^ i)
    {s : ℝ} (hs : 0 < s) {u : ℝ × ℝ} (hw : s⁻¹ • u ∈ Kc) {c : ℝ × ℝ}
    (hsc : ∀ᶠ y in 𝓝 u, χ y = χ (s⁻¹ • y) + c) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i χ u‖ ≤ (D / s) ^ i := by
  intro i h1 h2
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := s⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ) with hAdef
  have hA : ∀ y, A y = s⁻¹ • y := fun y => by simp [hAdef]
  have hAu : A u ∈ U := hKU (by rw [hA]; exact hw)
  have hW : IsOpen (A ⁻¹' U) := hU.preimage A.continuous
  have huW : u ∈ A ⁻¹' U := hAu
  have hcomp := A.iteratedFDerivWithin_comp_right hχ hU.uniqueDiffOn hW.uniqueDiffOn hAu
    (i := i) (by exact_mod_cast h2)
  rw [iteratedFDerivWithin_of_isOpen i hW huW, iteratedFDerivWithin_of_isOpen i hU hAu] at hcomp
  have hev : χ =ᶠ[𝓝 u] fun y => (χ ∘ A) y + c := by
    filter_upwards [hsc] with y hy
    rw [hy, Function.comp_apply, hA]
  have hcA : ContDiffAt ℝ i (χ ∘ A) u :=
    ((hχ.contDiffAt (hU.mem_nhds hAu)).comp u A.contDiff.contDiffAt).of_le (by exact_mod_cast h2)
  have hi0 : i ≠ 0 := by omega
  have e : iteratedFDeriv ℝ i χ u = iteratedFDeriv ℝ i (χ ∘ A) u := by
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    have : (fun y => (χ ∘ A) y + c) = (χ ∘ A) + fun _ => c := rfl
    rw [this, iteratedFDeriv_add_apply hcA contDiffAt_const, iteratedFDeriv_const_of_ne hi0,
      Pi.zero_apply, add_zero]
  rw [e, hcomp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  have hAn : ‖A‖ ≤ s⁻¹ := by
    rw [hAdef]
    refine (norm_smul_le (s⁻¹ : ℝ) (ContinuousLinearMap.id ℝ (ℝ × ℝ))).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos hsi]
    exact mul_le_of_le_one_right hsi.le ContinuousLinearMap.norm_id_le
  have hp : ∏ _j : Fin i, ‖A‖ ≤ (s⁻¹) ^ i := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hAn i
  have hDw : ‖iteratedFDeriv ℝ i χ (A u)‖ ≤ D ^ i := by rw [hA]; exact hD _ hw i h1 h2
  rw [div_eq_mul_inv, mul_pow]
  exact mul_le_mul hDw hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hDw)

/-- Faà di Bruno at order 1, at a point (companion of `d2_comp`). -/
lemma d1_comp {G : ℝ × ℝ → ℝ} {χ : ℝ × ℝ → ℝ × ℝ} {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hG : ContDiffOn ℝ 2 G V) (hχ : ContDiffOn ℝ 2 χ U) {u : ℝ × ℝ} (hu : u ∈ U) (hχu : χ u ∈ V)
    {C D : ℝ} (hC : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i G (χ u)‖ ≤ C)
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i χ u‖ ≤ D ^ i) :
    ‖fderiv ℝ (G ∘ χ) u‖ ≤ C * D := by
  have hW : IsOpen (U ∩ χ ⁻¹' V) := hχ.continuousOn.isOpen_inter_preimage hU hV
  have huW : u ∈ U ∩ χ ⁻¹' V := ⟨hu, hχu⟩
  have h12 : (1 : ℕ) ≤ 2 := by norm_num
  have key := norm_iteratedFDerivWithin_comp_le (n := 1) hG (hχ.mono inter_subset_left)
    (by exact_mod_cast h12) hV.uniqueDiffOn hW.uniqueDiffOn (fun _ hx => hx.2) huW (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hV hχu]; exact hC i (hi.trans h12))
    (fun i h1 h2 => by rw [iteratedFDerivWithin_of_isOpen i hW huW]; exact hD i h1 (h2.trans h12))
  rw [iteratedFDerivWithin_of_isOpen 1 hW huW, norm_iteratedFDeriv_one] at key
  simpa using key

/-- The bound (D/r)ⁱ for χ₊ at a point r > 1, u₂ ≥ 0, from D on the unit half circle. -/
lemma χu_bound {Du : ℝ} (hDu : ∀ x ∈ Ku 1, ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i χu x‖ ≤ Du ^ i)
    {u : ℝ × ℝ} (hr : 1 < Real.sqrt (u.1 ^ 2 + u.2 ^ 2)) (h2 : 0 ≤ u.2) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i χu u‖ ≤ (Du / Real.sqrt (u.1 ^ 2 + u.2 ^ 2)) ^ i := by
  set s := Real.sqrt (u.1 ^ 2 + u.2 ^ 2) with hsdef
  have hs : 0 < s := by linarith
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  have hrw : Real.sqrt ((s⁻¹ • u).1 ^ 2 + (s⁻¹ • u).2 ^ 2) = 1 := by
    rw [rad_smul hsi.le, ← hsdef, inv_mul_cancel₀ hs.ne']
  have hw : s⁻¹ • u ∈ Ku 1 := by
    refine ⟨hrw.ge, show _ ≤ (1 : ℝ) from hrw.le, ?_⟩
    show 0 ≤ (s⁻¹ • u).2
    rw [Prod.smul_snd, smul_eq_mul]; exact mul_nonneg hsi.le h2
  refine scaled_bound isOpen_Uu χu_contDiffOn (Ku_sub 1) hDu hs hw (c := (Real.log s, 0)) ?_
  filter_upwards [(isOpen_lt continuous_const radius_continuous).mem_nhds
    (show (0 : ℝ) < Real.sqrt (u.1 ^ 2 + u.2 ^ 2) from hs)] with y hy
  have hy' : 0 < Real.sqrt ((s⁻¹ • y).1 ^ 2 + (s⁻¹ • y).2 ^ 2) := by
    rw [rad_smul hsi.le]; exact mul_pos hsi hy
  have := χu_smul hs hy'
  rwa [smul_inv_smul₀ hs.ne'] at this

lemma χd_bound {Dd : ℝ} (hDd : ∀ x ∈ Kd 1, ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i χd x‖ ≤ Dd ^ i)
    {u : ℝ × ℝ} (hr : 1 < Real.sqrt (u.1 ^ 2 + u.2 ^ 2)) (h2 : u.2 ≤ 0) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i χd u‖ ≤ (Dd / Real.sqrt (u.1 ^ 2 + u.2 ^ 2)) ^ i := by
  set s := Real.sqrt (u.1 ^ 2 + u.2 ^ 2) with hsdef
  have hs : 0 < s := by linarith
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  have hrw : Real.sqrt ((s⁻¹ • u).1 ^ 2 + (s⁻¹ • u).2 ^ 2) = 1 := by
    rw [rad_smul hsi.le, ← hsdef, inv_mul_cancel₀ hs.ne']
  have hw : s⁻¹ • u ∈ Kd 1 := by
    refine ⟨hrw.ge, show _ ≤ (1 : ℝ) from hrw.le, ?_⟩
    show (s⁻¹ • u).2 ≤ 0
    rw [Prod.smul_snd, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos hsi.le h2
  refine scaled_bound isOpen_Ud χd_contDiffOn (Kd_sub 1) hDd hs hw (c := (Real.log s, 0)) ?_
  filter_upwards [(isOpen_lt continuous_const radius_continuous).mem_nhds
    (show (0 : ℝ) < Real.sqrt (u.1 ^ 2 + u.2 ^ 2) from hs)] with y hy
  have hy' : 0 < Real.sqrt ((s⁻¹ • y).1 ^ 2 + (s⁻¹ • y).2 ^ 2) := by
    rw [rad_smul hsi.le]; exact mul_pos hsi hy
  have := χd_smul hs hy'
  rwa [smul_inv_smul₀ hs.ne'] at this

/-- The two chart-composition bounds with C·r and D/r: ≤ 2CD² and ≤ CD. -/
lemma chart_numbers {C D r : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) :
    2 * (C * r) * (D / r) ^ 2 ≤ 2 * C * D ^ 2 ∧ C * r * (D / r) = C * D := by
  have hr0 : r ≠ 0 := by positivity
  constructor
  · have e : 2 * (C * r) * (D / r) ^ 2 = 2 * C * D ^ 2 / r := by
      field_simp
    rw [e]
    exact div_le_self (by positivity) hr
  · field_simp

/-! ## The bounds off the seams, on the whole plane -/

/-- Off finitely many circles about 0 and lines through 0: ‖DΨ‖ ≤ L, DΨ differentiable, ‖D²Ψ‖ ≤ L. -/
theorem baseStream_offSeam (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (l : ℝ) :
    ∃ (L : NNReal) (R A : Finset ℝ), ∀ u : ℝ × ℝ, Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R →
      (∀ b ∈ A, Seam.lineF b u ≠ 0) →
      ‖fderiv ℝ (baseStream l) u‖ ≤ L ∧ DifferentiableAt ℝ (fderiv ℝ (baseStream l)) u ∧
        ‖fderiv ℝ (fderiv ℝ (baseStream l)) u‖ ≤ L := by
  obtain ⟨K, T, C, hC0, hG⟩ := Gs_growth l
  obtain ⟨Du, hDu1, hDu⟩ := chart_bound isOpen_Uu χu_contDiffOn (isCompact_Ku 1) (Ku_sub 1)
  obtain ⟨Dd, hDd1, hDd⟩ := chart_bound isOpen_Ud χd_contDiffOn (isCompact_Kd 1) (Kd_sub 1)
  set D := max Du Dd with hDdef
  have hD1 : 1 ≤ D := le_max_of_le_left hDu1
  have hD0 : 0 ≤ D := by linarith
  set L0 := 2 * C * D ^ 2 + C * D with hL0def
  have hL0 : 0 ≤ L0 := by positivity
  set V : Set (ℝ × ℝ) := strip ∩ ((Prod.fst ⁻¹' (↑K : Set ℝ)ᶜ) ∩ (Prod.snd ⁻¹' (↑T : Set ℝ)ᶜ))
  have hV : IsOpen V := isOpen_strip.inter
    ((K.isClosed.isOpen_compl.preimage continuous_fst).inter
      (T.isClosed.isOpen_compl.preimage continuous_snd))
  have hGV : ContDiffOn ℝ 2 (Gs l) V := fun q hq => (hG q hq.1 hq.2.1 hq.2.2).1.contDiffWithinAt
  refine ⟨⟨L0, hL0⟩, insert 1 (K.image Real.exp), insert 0 (T ∪ T.image Neg.neg), ?_⟩
  intro u hR hA'
  set r := Real.sqrt (u.1 ^ 2 + u.2 ^ 2) with hr_def
  have hr1 : r ≠ 1 := fun h => hR (Finset.mem_insert.2 (Or.inl h))
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · -- inside the disc Ψ is locally zero
    have hz := zero_near l hlt
    have h0 := d2_of_germ hz contDiffAt_const (L := L0) (by
      rw [iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0), Pi.zero_apply, norm_zero]
      exact hL0)
    refine ⟨?_, h0.1, h0.2⟩
    rw [hz.fderiv_eq, fderiv_const_apply, norm_zero]
    exact hL0
  have hr0 : 0 < r := by linarith
  have hξ0 : 0 < Real.log r := Real.log_pos hgt
  have hξK : Real.log r ∉ K := fun h => hR (Finset.mem_insert.2 (Or.inr
    (Finset.mem_image.2 ⟨_, h, Real.exp_log hr0⟩)))
  have hu2 : u.2 ≠ 0 := by
    have := hA' 0 (Finset.mem_insert_self _ _)
    simp only [Seam.lineF, Real.sin_zero, Real.cos_zero] at this
    intro h; apply this; rw [h]; ring
  have hz : zc u ≠ 0 := zc_ne hu2
  have hexp : Real.exp (Real.log r) = r := Real.exp_log hr0
  obtain ⟨n2, n1⟩ := chart_numbers (D := D) hC0 hgt.le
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
    have hCb : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i (Gs l) (χd u)‖ ≤ C * r := fun i hi => by
      have h1 : (χd u).1 = Real.log r := by rw [hχ]
      have := hb.2 i hi; rwa [h1, hexp] at this
    have hDs : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i χd u‖ ≤ (D / r) ^ i := fun i h1 h2 =>
      (χd_bound hDd hgt hneg.le i h1 h2).trans
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (le_max_right _ _) hr0.le) i)
    have hUd : u ∈ Ud := Kd_sub (Real.sqrt (u.1 ^ 2 + u.2 ^ 2)) ⟨hgt.le, show Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ≤ Real.sqrt (u.1 ^ 2 + u.2 ^ 2) from le_rfl, hneg.le⟩
    obtain ⟨hc, hbound⟩ := d2_comp isOpen_Ud hV hGV χd_contDiffOn hUd hq hCb hDs
    have hb1 := d1_comp isOpen_Ud hV hGV χd_contDiffOn hUd hq hCb hDs
    have hgerm : baseStream l =ᶠ[𝓝 u] -(Gs l ∘ χd) := by
      filter_upwards [(isOpen_lt continuous_const radius_continuous).mem_nhds hgt,
        (isOpen_lt continuous_snd continuous_const).mem_nhds hneg] with y hy1 hy2
      exact stream_down hA l hy1 hy2
    have h2 := d2_of_germ hgerm hc.neg (L := L0) (by
      rw [iteratedFDeriv_neg_apply, norm_neg]
      exact hbound.trans (n2.trans (le_add_of_nonneg_right (by positivity))))
    refine ⟨?_, h2.1, h2.2⟩
    have hf : fderiv ℝ (baseStream l) u = -fderiv ℝ (Gs l ∘ χd) u := by
      rw [hgerm.fderiv_eq]; exact fderiv_neg
    rw [hf, norm_neg]
    exact hb1.trans (n1.le.trans (le_add_of_nonneg_left (by positivity)))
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
    have hCb : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i (Gs l) (χu u)‖ ≤ C * r := fun i hi => by
      have h1 : (χu u).1 = Real.log r := by rw [hχ]
      have := hb.2 i hi; rwa [h1, hexp] at this
    have hDs : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i χu u‖ ≤ (D / r) ^ i := fun i h1 h2 =>
      (χu_bound hDu hgt hpos.le i h1 h2).trans
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (le_max_left _ _) hr0.le) i)
    have hUu : u ∈ Uu := Ku_sub (Real.sqrt (u.1 ^ 2 + u.2 ^ 2)) ⟨hgt.le, show Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ≤ Real.sqrt (u.1 ^ 2 + u.2 ^ 2) from le_rfl, hpos.le⟩
    obtain ⟨hc, hbound⟩ := d2_comp isOpen_Uu hV hGV χu_contDiffOn hUu hq hCb hDs
    have hb1 := d1_comp isOpen_Uu hV hGV χu_contDiffOn hUu hq hCb hDs
    have hgerm : baseStream l =ᶠ[𝓝 u] Gs l ∘ χu := by
      filter_upwards [(isOpen_lt continuous_const radius_continuous).mem_nhds hgt,
        (isOpen_lt continuous_const continuous_snd).mem_nhds hpos] with y hy1 hy2
      exact stream_up hA l hy1 hy2
    have h2 := d2_of_germ hgerm hc (L := L0)
      (hbound.trans (n2.trans (le_add_of_nonneg_right (by positivity))))
    refine ⟨?_, h2.1, h2.2⟩
    rw [hgerm.fderiv_eq]
    exact hb1.trans (n1.le.trans (le_add_of_nonneg_left (by positivity)))

/-- **Statement 2.** The conclusion of `baseStream_d2` at every point of the plane. -/
theorem baseStream_d2_global (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (l : ℝ) :
    ∃ (L : NNReal) (R A : Finset ℝ), ∀ u : ℝ × ℝ, Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R →
      (∀ b ∈ A, Seam.lineF b u ≠ 0) →
      DifferentiableAt ℝ (fderiv ℝ (baseStream l)) u ∧ ‖fderiv ℝ (fderiv ℝ (baseStream l)) u‖ ≤ L := by
  obtain ⟨L, R, A, h⟩ := baseStream_offSeam hA l
  exact ⟨L, R, A, fun u hu hb => (h u hu hb).2⟩

/-- **Statement 3.** ∇Ψ is Lipschitz on the whole plane. -/
theorem baseGrad_lipschitz_global (hR : Base.RadialKnotsData)
    (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (hW : Base.WallKnotData)
    (hX : Base.AxisKnotData) (l : ℝ) :
    ∃ L : NNReal, LipschitzWith L (fderiv ℝ (baseStream l)) := by
  obtain ⟨L, R, A, h⟩ := baseStream_offSeam hA l
  refine ⟨L, lipschitzOnWith_univ.1 ?_⟩
  exact Seam.lipschitzOn_of_seams convex_univ (c := 1) one_ne_zero (fun _ => mem_univ _)
    ((baseStream_contDiff hR hA hW hX l).continuous_fderiv one_ne_zero) R A
    fun u _ hu hb => (h u hu hb).2

/-- **Statement 4.** ∇Ψ is bounded on the whole plane. -/
theorem baseGrad_bounded (hR : Base.RadialKnotsData)
    (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (hW : Base.WallKnotData)
    (hX : Base.AxisKnotData) (l : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖fderiv ℝ (baseStream l) x‖ ≤ B := by
  obtain ⟨L, R, A, h⟩ := baseStream_offSeam hA l
  have hc := baseStream_contDiff hR hA hW hX l
  have hlip : LipschitzWith L (baseStream l) := lipschitzOnWith_univ.1
    (Seam.lipschitzOn_of_seams convex_univ (c := 1) one_ne_zero (fun _ => mem_univ _) hc.continuous
      R A fun u _ hu hb => ⟨hc.differentiable one_ne_zero u, (h u hu hb).1⟩)
  exact ⟨L, L.2, fun x => norm_fderiv_le_of_lipschitz ℝ hlip⟩

end Karman.Wake.BaseStream

/-! ## 5. The centre transport field -/

namespace Karman.Wake
open Set Filter MeasureTheory
open scoped Topology

/-- The centre transport field b = e₁ + C_l = ∇^⊥Ψ (zero in the disc), defined at every point. -/
def centreField (l : ℝ) : Point → Idx → ℝ := fun x k => e₁ k + baseFlow l x k

lemma centreField_zero (l : ℝ) (x : Point) :
    centreField l x 0 = fderiv ℝ (baseStream l) x ((0 : ℝ), (1 : ℝ)) := by
  simp [centreField, e₁, baseFlow]

lemma centreField_one (l : ℝ) (x : Point) :
    centreField l x 1 = -fderiv ℝ (baseStream l) x ((1 : ℝ), (0 : ℝ)) := by
  simp [centreField, e₁, baseFlow]

lemma apply_le_of_unit (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) (hv : ‖v‖ = 1) : |L v| ≤ ‖L‖ := by
  have := L.le_opNorm v
  rwa [hv, mul_one, Real.norm_eq_abs] at this

lemma norm_e1' : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
lemma norm_e2' : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp

theorem measurable_centreB (l : ℝ) : Measurable (centreField l) :=
  measurable_pi_lambda _ fun k => measurable_const.add
    ((measurable_pi_apply k).comp (measurable_baseFlow l))

theorem centreField_le (l : ℝ) {B : ℝ} (hB : ∀ x, ‖fderiv ℝ (baseStream l) x‖ ≤ B) :
    ∀ x k, |centreField l x k| ≤ B := fun x => Fin.forall_fin_two.2
  ⟨by rw [centreField_zero]; exact (apply_le_of_unit _ _ norm_e2').trans (hB x),
   by rw [centreField_one, abs_neg]; exact (apply_le_of_unit _ _ norm_e1').trans (hB x)⟩

theorem centreField_lipschitz (l : ℝ) {L : NNReal} (hL : LipschitzWith L (fderiv ℝ (baseStream l))) :
    LipschitzWith L (centreField l) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (dist_pi_le_iff (by positivity)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [centreField_zero, centreField_zero, Real.dist_eq, ← _root_.sub_apply]
    refine (apply_le_of_unit _ _ norm_e2').trans ?_
    rw [← dist_eq_norm]; exact hL.dist_le_mul x y
  · rw [centreField_one, centreField_one, Real.dist_eq, neg_sub_neg, ← _root_.sub_apply]
    refine (apply_le_of_unit _ _ norm_e1').trans ?_
    rw [← dist_eq_norm, dist_comm x y]; exact hL.dist_le_mul y x

/-- The linear map φ ↦ (φ(0, 1), −φ(1, 0)): b = e₁ + C_l = Φ(DΨ). -/
def perpCLM : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] (Idx → ℝ) :=
  ContinuousLinearMap.pi fun k : Idx => if k = 0 then ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
    else -ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))

lemma centreField_eq (l : ℝ) : centreField l = fun y => perpCLM (fderiv ℝ (baseStream l) y) := by
  funext y
  funext k
  revert k
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [centreField_zero]; simp [perpCLM]
  · rw [centreField_one]; simp [perpCLM]

/-- ∂₀b₀ + ∂₁b₁ = 0 wherever DΨ is differentiable. -/
lemma centreField_div_at (hR : Base.RadialKnotsData)
    (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (hW : Base.WallKnotData)
    (hX : Base.AxisKnotData) (l : ℝ) {x : Point}
    (hd : DifferentiableAt ℝ (fderiv ℝ (baseStream l)) x) :
    partialD 0 (centreField l) x 0 + partialD 1 (centreField l) x 1 = 0 := by
  have hc := BaseStream.baseStream_contDiff hR hA hW hX l
  set f'' := fderiv ℝ (fderiv ℝ (baseStream l)) x
  have hsym : ∀ v w : ℝ × ℝ, f'' v w = f'' w v :=
    second_derivative_symmetric_of_eventually (f := baseStream l)
      (Filter.Eventually.of_forall fun y => (hc.differentiable one_ne_zero y).hasFDerivAt)
      hd.hasFDerivAt
  have hb : HasFDerivAt (centreField l) (perpCLM.comp f'') x := by
    rw [centreField_eq]
    exact perpCLM.hasFDerivAt.comp x hd.hasFDerivAt
  unfold partialD
  rw [hb.fderiv]
  have h0 : (perpCLM.comp f'') (axis 0) 0 = f'' ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
    simp [perpCLM, axis]
  have h1 : (perpCLM.comp f'') (axis 1) 1 = -f'' ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
    simp [perpCLM, axis]
  rw [h0, h1, hsym]; ring

/-- **Statement 5.** The centre transport field: measurable, bounded, Lipschitz, divergence-free a.e. on Ω,
and a representative of e₁ + C_l (everywhere, by definition). -/
theorem centreField_props (hR : Base.RadialKnotsData)
    (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (hW : Base.WallKnotData)
    (hX : Base.AxisKnotData) (l : ℝ) :
    Measurable (centreField l) ∧ (∃ B : ℝ, ∀ x k, |centreField l x k| ≤ B) ∧
      (∃ L : NNReal, LipschitzWith L (centreField l)) ∧
      (∀ᵐ x ∂dx, partialD 0 (centreField l) x 0 + partialD 1 (centreField l) x 1 = 0) ∧
      (∀ᵐ x ∂dx, ∀ k, centreField l x k = e₁ k + baseFlow l x k) := by
  obtain ⟨B, -, hB⟩ := BaseStream.baseGrad_bounded hR hA hW hX l
  obtain ⟨L, hL⟩ := BaseStream.baseGrad_lipschitz_global hR hA hW hX l
  refine ⟨measurable_centreB l, ⟨B, centreField_le l hB⟩, ⟨L, centreField_lipschitz l hL⟩, ?_,
    ae_of_all _ fun _ _ => rfl⟩
  refine ae_restrict_of_ae ?_
  filter_upwards [hL.ae_differentiableAt (μ := volume)] with x hx
  exact centreField_div_at hR hA hW hX l hx

/-! ## 6. The rotated lower form of §14.1 for the centre base transport -/

open VK VK.DriftStrain in
/-- **Statement 6.** `drift_strain_lower` at κ = rotKappa 1, b = centreField LC, c = LC:
−η‖γ w‖² + ∫_Ω q(x, (ι w)(x)) dx ≤ Re[(1 − iδ)·λ_c·⟨w, 𝒯(e₁ + C) w⟩], 𝒯(e₁ + C) = `baseTransport LC`. -/
theorem centre_drift_strain (hR : Base.RadialKnotsData)
    (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (hW : Base.WallKnotData)
    (hX : Base.AxisKnotData) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (w : Vκ (rotKappa 1)) :
    -η * ‖γ (rotKappa 1) w‖ ^ 2 +
        ∫ x, q (centreField LC) LC δ η x ((ι (rotKappa 1) w : Mass) x) ∂dx ≤
      ((1 - (δ : ℂ) * Complex.I) * ((LC : ℂ) * inner ℂ w (baseTransport LC w))).re := by
  obtain ⟨hm, ⟨B, hB⟩, ⟨Kb, hKb⟩, hdiv, hrep⟩ := centreField_props hR hA hW hX LC
  have hc : (0 : ℝ) ≤ LC := by norm_num [LC]
  have h := drift_strain_lower (centreField LC) (rotKappa 1) hm B hB hKb hdiv hc hδ hη w
  rwa [← baseTransport_eq_of_ae LC hm hB hrep] at h

end Karman.Wake

#print axioms Karman.Wake.BaseStream.Gs_growth
#print axioms Karman.Wake.BaseStream.baseStream_d2_global
#print axioms Karman.Wake.BaseStream.baseGrad_lipschitz_global
#print axioms Karman.Wake.BaseStream.baseGrad_bounded
#print axioms Karman.Wake.centreField_props
#print axioms Karman.Wake.centre_drift_strain
