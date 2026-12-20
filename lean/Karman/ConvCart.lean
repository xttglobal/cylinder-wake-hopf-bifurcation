import Karman.ConvRep
import Karman.HQOrth
import Karman.BaseLocDone

/-! # `ConvCart` reduced to a Lebesgue-integral identity

`ConvCart A` (`ConvRep.lean`, BLOCKED) pairs `em (toVκ w)` with `flatFeature` of a convection triple.
Here the Hilbert-space pairing is removed: for every square-integrable flat triple `F`,

  `⟪em (toVκ w), flatFeature F⟫ = ∫_Ω conj(curl w) · curlFn F + √κ (conj w₀ · velFn F₀ + conj w₁ · velFn F₁)`

(`inner_em_flatFeature`), and the convection triples are square integrable unconditionally
(`goodF_conv` with `baseLocOpen`). Hence `ConvCart A ↔ ConvInt A` (`convCart_iff_int`), where `ConvInt A`
is the same identity with the left side the explicit integral of the pointwise integrand `flatPair`.
On the direct side the curl slot vanishes identically (`curlFn_convP_direct`).
-/

noncomputable section
namespace Karman.Wake
namespace Stress
open MeasureTheory Set Filter
open scoped ComplexConjugate Real

/-- The pointwise integrand of the pairing of a trial field `u` with the flat triple `F`. -/
def flatPair (F : Flat) (u : Field ℂ) (x : Point) : ℂ :=
  conj (VK.curlAt u x) * curlFn F x + sk * (conj (u x 0) * velFn F x 0 + conj (u x 1) * velFn F x 1)

/-- **The feature pairing as an integral**, for any square-integrable flat triple. -/
theorem inner_em_flatFeature {F : Flat} (hF : FL2 F) (w : VK.TestSol κ₁) :
    inner ℂ (VK.em κ₁ (VK.toVκ κ₁ w)) (flatFeature F) = ∫ x, flatPair F w.val x ∂dx := by
  rw [flatFeature_of hF, VK.em_apply, WithLp.prod_inner_apply]
  rw [VK.ι_toVκ, VK.ι₀_apply, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [curlMap_toVκ_ae w, MemLp.coeFn_toLp hF.1, MemLp.coeFn_toLp hF.2,
    Lp.coeFn_smul ((Real.sqrt κ₁ : ℝ) : ℂ) (VK.ι₀ₗ κ₁ w), VK.coeFn_ι₀ₗ κ₁ w] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, Pi.smul_apply, h5, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [flatPair, RCLike.inner_apply', VK.vec_apply]
  rw [show ((Real.sqrt κ₁ : ℝ) : ℂ) = sk from rfl, conj_sk]

/-- On the direct side the curl slot of a convection triple is identically zero. -/
lemma curlFn_convP_direct (P : ℕ → ℝ → ℝ → ℂ) (o : ℕ) (L Dx Dt : ℝ → ℝ → ℂ) :
    curlFn (convP P false o L Dx Dt) = 0 := by
  funext x
  simp [curlFn, atHalf, convP, convOf]

/-- The convection triples are square integrable (unconditionally, `baseLocOpen`). -/
lemma fl2_conv (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) (o : Fin 2) :
    FL2 (convP progField (decide (k = 1)) o (trialLap A k n) (trialDx A k n) (trialDt A k n)) :=
  (goodF_conv A k n baseLocOpen o o.isLt).fl2

/-- `ConvCart` with the pairing written as an explicit Lebesgue integral over Ω (**BLOCKED** where it is
used; it is equivalent to `ConvCart A` by `convCart_iff_int`). -/
def ConvInt (A : TrialData.TrialArchive) : Prop :=
  ∀ (k : Fin 2) (n : Fin 6) (o : Fin 2) (w : VK.TestSol κ₁),
    ∫ x, flatPair (convP progField (decide (k = 1)) o
        (trialLap A k n) (trialDx A k n) (trialDt A k n)) w.val x ∂dx =
      if o = 0 then
        (LC : ℂ) * (if k = 1 then conj (transForm (transportField LC) w (trialSol A k n))
          else transForm (transportField LC) (trialSol A k n) w)
      else
        (LC : ℂ) * (H0 : ℂ) *
          (if k = 1 then conj (deriv (fun l => transForm (transportField l) w (trialSol A k n)) LC)
          else deriv (fun l => transForm (transportField l) (trialSol A k n) w) LC)

/-- **`ConvCart A ↔ ConvInt A`**, unconditionally. -/
theorem convCart_iff_int (A : TrialData.TrialArchive) : ConvCart A ↔ ConvInt A := by
  unfold ConvCart ConvInt
  refine forall_congr' fun k => forall_congr' fun n => forall_congr' fun o => forall_congr' fun w => ?_
  rw [inner_em_flatFeature (fl2_conv A k n o) w]

/-! ## Order 1 from order 0 along λ

`progField 7 … 11 = H0 · ∂_λ (f₂ … f₆)`. With `fieldAt l` the program fields with the base flow at `λ = l`
(`f₀, f₁` unchanged, `f₂ … f₆` at `l`), order 1 of `ConvInt` follows from two strictly smaller statements:
* `ConvZeroNear A`: the order-0 identity with the base flow at `λ = l`, for all `l` near `λ_c`
  (its instance `l = λ_c` is order 0 of `ConvInt`, `convP_fieldAt_LC`);
* `ConvDiffInt A`: differentiation in `λ` under the integral at `λ_c`.
-/

/-- The program fields with the base flow at `λ = l`: `f₀ = e^{−ξ}`, `f₁ = e^{ξ}`, `f₂ … f₆` at `l`. -/
def fieldAt (l : ℝ) (m : ℕ) (ξ θ : ℝ) : ℂ :=
  if m = 0 then ((Real.exp (-ξ) : ℝ) : ℂ)
  else if m = 1 then ((Real.exp ξ : ℝ) : ℂ)
  else if m ≤ 6 then ((baseFieldAt l m ξ θ : ℝ) : ℂ)
  else 0

lemma convP_fieldAt_LC (adj : Bool) (L Dx Dt : ℝ → ℝ → ℂ) :
    convP (fieldAt LC) adj 0 L Dx Dt = convP progField adj 0 L Dx Dt := by
  funext slot ξ θ
  simp [convP, convOf, fieldAt, progField]

/-- The left side of `ConvInt` for the fields `P`. -/
def convLHS (A : TrialData.TrialArchive) (P : ℕ → ℝ → ℝ → ℂ) (k : Fin 2) (n : Fin 6) (o : ℕ)
    (w : VK.TestSol κ₁) : ℂ :=
  ∫ x, flatPair (convP P (decide (k = 1)) o (trialLap A k n) (trialDx A k n) (trialDt A k n)) w.val x ∂dx

/-- **BLOCKED** (order 0 with the base flow at `λ = l`, for `l` near `λ_c`). Reason: the chain rule from the
flat derivatives of `baseFlat l` to the Cartesian velocity and vorticity of `baseStream l` across the spline
seams and the fold `θ ↦ |θ|`, the change of variables to the half-strip, and the integrations by parts
removing `∇(b·v)` (`notes/lean/convrep_signs.py` gives the integrand identities). -/
def ConvZeroNear (A : TrialData.TrialArchive) : Prop :=
  ∀ᶠ l in nhds LC, ∀ (k : Fin 2) (n : Fin 6) (w : VK.TestSol κ₁),
    convLHS A (fieldAt l) k n 0 w =
      (LC : ℂ) * (if k = 1 then conj (transForm (transportField l) w (trialSol A k n))
        else transForm (transportField l) (trialSol A k n) w)

/-- **BLOCKED** (differentiation in `λ` under the integral). Reason: needs `l ↦ baseFieldAt l m ξ θ`
differentiable at `λ_c` with `∂_λ` commuting with the flat `∂_ξ, ∂_θ`, and a dominating function on the
support `|x| ≤ e^{ξL}` of the trial fields. -/
def ConvDiffInt (A : TrialData.TrialArchive) : Prop :=
  ∀ (k : Fin 2) (n : Fin 6) (w : VK.TestSol κ₁),
    HasDerivAt (fun l => convLHS A (fieldAt l) k n 0 w) ((H0 : ℂ)⁻¹ * convLHS A progField k n 1 w) LC

lemma H0C_ne_zero : (H0 : ℂ) ≠ 0 := by
  rw [Ne, Complex.ofReal_eq_zero]; norm_num [H0]

lemma deriv_conj_fn (f : ℝ → ℂ) (x : ℝ) : deriv (fun l => conj (f l)) x = conj (deriv f x) :=
  deriv.star

/-- **`ConvInt A` from order 0 near `λ_c` and differentiation under the integral.** -/
theorem convInt_of_near (A : TrialData.TrialArchive) (hZ : ConvZeroNear A) (hD : ConvDiffInt A) :
    ConvInt A := by
  intro k n o w
  by_cases ho : o = 0
  · subst ho
    rw [if_pos rfl]
    have h := hZ.self_of_nhds k n w
    simp only [convLHS] at h
    rw [convP_fieldAt_LC] at h
    exact h
  · have ho1 : o = 1 := by fin_cases o <;> simp_all
    subst ho1
    rw [if_neg (by decide)]
    have hev : (fun l => convLHS A (fieldAt l) k n 0 w) =ᶠ[nhds LC] fun l =>
        (LC : ℂ) * (if k = 1 then conj (transForm (transportField l) w (trialSol A k n))
          else transForm (transportField l) (trialSol A k n) w) :=
      hZ.mono fun l hl => hl k n w
    have hd := (hD k n w).deriv
    rw [hev.deriv_eq, deriv_const_mul_field'] at hd
    have e : ∫ x, flatPair (convP progField (decide (k = 1)) ((1 : Fin 2) : ℕ)
        (trialLap A k n) (trialDx A k n) (trialDt A k n)) w.val x ∂dx = convLHS A progField k n 1 w := rfl
    rw [e]
    have hH := H0C_ne_zero
    by_cases hk : k = 1
    · simp only [hk, if_true] at hd ⊢
      rw [deriv_conj_fn] at hd
      field_simp at hd ⊢
      linear_combination -hd
    · simp only [hk, if_false] at hd ⊢
      field_simp at hd ⊢
      linear_combination -hd

/-- **`ConvCart A` from order 0 near `λ_c` and differentiation under the integral** (both BLOCKED). -/
theorem convCart_of_near (A : TrialData.TrialArchive) (hZ : ConvZeroNear A) (hD : ConvDiffInt A) :
    ConvCart A :=
  (convCart_iff_int A).2 (convInt_of_near A hZ hD)

/-- **`ConvRep` with the fixed operators** from the same two hypotheses. -/
theorem convRep_of_near (A : TrialData.TrialArchive) (hZ : ConvZeroNear A) (hD : ConvDiffInt A) :
    ConvRep A (baseTransport LC) convT₁ :=
  convRep_of_cart A (convCart_of_near A hZ hD)

end Stress
end Karman.Wake

#print axioms Karman.Wake.Stress.inner_em_flatFeature
#print axioms Karman.Wake.Stress.curlFn_convP_direct
#print axioms Karman.Wake.Stress.convCart_iff_int
#print axioms Karman.Wake.Stress.convInt_of_near
#print axioms Karman.Wake.Stress.convRep_of_near
