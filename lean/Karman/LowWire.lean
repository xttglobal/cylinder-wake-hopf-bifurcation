import Karman.FreqPencil
import Karman.CentreForm
import Karman.RotationData

/-! # `low`'s lower form and factorisation from one centre statement per frequency

Spec `notes/lean/low-wire-spec.md`. The k ≥ 2 analogue of `bandCore_of_centre` (CentreWire.lean): for 2 ≤ k ≤ 11,
`lowCore St k` is one statement about the fixed operator `centreK k` (FreqPencil.lean): its rotated lower form with
the reserves .0099‖∇w‖² + .0039‖w‖₂² (the separation program's .010, .004 cut by 1e-4 to absorb the doubles
fl(k·8.5561), .010, .004 against Lean's decimals, `notes/lean/low-rotated-plan.md`, "Program constants against
Lean's"), and the factorisation clause of `low` with
`centreK k` in place of B. With `low_compare`'s pieces it gives every clause of `low` (Main.lean l. 314–341)
except the kernel clause, at every crossing point l, for L = `UKz z gs k l`.

The transfer (`lower_of_centre_imag`, CentreForm.lean):
  `UKz − centreK = R₁ + R₂ + (s·i)𝒩`, s = k(λ_c/l)Im z − 8.5561k,
`R₁ = λ_c𝒯(1_{r<1600}φ)` (kept as the binder's remainder, Dc = λ_c·2e-7·64.75), `R₂` the gradient term, the base
change and the outer correction (D' = |l − λ_c|/l, W = .32|l − λ_c| + λ_c·2e-6, n = 0). The mass mismatch costs
|Im d|·|s| = δ_k|s| ≤ δ_k·.00251k on the mass reserve; the hypothesis on Im z is
`|λ_c/l·Im z(l) − 8.5561| < .00251`, exactly `tracked_band` (JetRoot.lean l. 59–61), which the main proof supplies at
CylinderHarmonics.lean l. 97 from `root` (l. 17; CylinderSpectral.lean l. 491, 579). θ = .009.
-/

noncomputable section
namespace Karman.Wake
namespace Freq
open MeasureTheory VK

/-- The rotation factor d_k = 1 − iδ_k. -/
abbrev dRotK (k : ℕ) : ℂ := 1 - (rotDelta k : ℂ) * Complex.I

/-- **The centre statement at frequency k.** The rotated lower form of `centreK k` with the reserves .0099, .0039 (cut from .010, .004) of
the separation program at k = 2…11, and the factorisation clause of `low` (Main.lean l. 334–340) with `centreK k` in
place of B. -/
def lowCore (St : Type) [NormedAddCommGroup St] [InnerProductSpace ℂ St] (k : ℕ) : Prop :=
  ∃ (n : ℕ) (Λ : HSK k →L[ℂ] EuclideanSpace ℂ (Fin n)) (P : HSK k →L[ℂ] St),
    (∀ v, ‖P v‖ ≤ ‖v‖) ∧
    (∀ w, ((5404319552844595/18014398509481984:ℝ) - rotGamma k) * ‖w‖ ^ 2 + 0.0099 * gK k w ^ 2 +
        0.0039 * mK k w ^ 2 ≤ (dRotK k * inner ℂ w (centreK k w)).re + ‖Λ w‖ ^ 2) ∧
    (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
       (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → HSK k)
       (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
      (∀ x y w, inner ℂ x (Λ w) - inner ℂ (centreK k (v x y)) w = inner ℂ (T x y) (P w)) ∧
      (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * mK k (v x y))^2 ≤
        ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
      (∀ x, 0 ≤ (inner ℂ x (((max (rotUpper k true) (rotUpper k false)-e : ℝ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))

/-- **Split form of `low_compare`.** `UKz z gs k l = centreK k + R₁ + R₂ + (s·i)𝒩` with s = k(λ_c/l)Im z − 8.5561k,
`R₁` bounded by λ_c·2e-7·64.75 and `R₂` by the gradient/mass constants (no mass–mass term). -/
theorem low_split (z : ℝ → ℂ) (gs : ℝ → Point → Idx → ℝ) {φ : Point → Idx → ℝ} {l : ℝ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hs : SteadyCmp (gs l) φ) (hP : BaseChangeCertified)
    (hz : (z l).re = 0) {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 12) :
    ∃ R₁ R₂ : HSK k →L[ℂ] HSK k,
      UKz z gs k l = centreK k + R₁ + R₂ +
        ((((k : ℝ) * (LC / l * (z l).im) - 8.5561 * k : ℝ) : ℂ) * Complex.I) • massOp (kapK k) ∧
      (∀ v w, ‖inner ℂ w (R₁ v)‖ ≤ LC * 0.0000002 * 64.75 * ‖v‖ * ‖w‖) ∧
      (∀ v w, ‖inner ℂ w (R₂ v)‖ ≤ |l - LC| / l * gK k v * gK k w +
        (0.32 * |l - LC| + LC * 0.000002) * mK k v * gK k w + 0 * mK k v * mK k w) := by
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨hL1, hL2⟩ := LC_gt
  have hlpos : 0 < l := by linarith
  have hlc : |l - LC| ≤ 0.04 := abs_le.2 ⟨by linarith, by linarith⟩
  have hLn : ‖(LC : ℂ)‖ = LC := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  obtain ⟨hi, ho, B, hBi, hBo, hsplit⟩ := steadyK_split (kapK k) hs
  refine ⟨(LC : ℂ) • VK.transOp (kapK k) _ hi B hBi,
    (((LC / l : ℝ) : ℂ) - 1) • gradOp (kapK k) +
      (LC : ℂ) • (baseTransportK (kapK k) l - baseTransportK (kapK k) LC) +
      (LC : ℂ) • VK.transOp (kapK k) _ ho B hBo, ?_, ?_, ?_⟩
  · have hcoef : ((LC / l : ℝ) : ℂ) * k * z l = ((8.5561 * k : ℝ) : ℂ) * Complex.I +
        (((k : ℝ) * (LC / l * (z l).im) - 8.5561 * k : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hz]
      · simp [hz]; ring
    rw [UKz, centreK, hsplit, hcoef]
    module
  · intro v w
    simp only [ContinuousLinearMap.smul_apply, inner_smul_right]
    rw [norm_mul, hLn]
    have a := innerK_bound (kapK k) hs hi hBi v w
    have hc := cL4_kapK_le hk2 (by omega)
    have hv := norm_nonneg v
    have hw := norm_nonneg w
    calc LC * ‖inner ℂ w (VK.transOp (kapK k) _ hi B hBi v)‖
        ≤ LC * ((66.5 * 0.0000002) * L4.cL4 (kapK k) * ‖w‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left a LC_nonneg
      _ = LC * 0.0000002 * (66.5 * L4.cL4 (kapK k)) * (‖v‖ * ‖w‖) := by ring
      _ ≤ LC * 0.0000002 * 64.75 * (‖v‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc (mul_nonneg LC_nonneg (by norm_num))) (mul_nonneg hv hw)
      _ = _ := by ring
  · intro x y
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
      inner_smul_right, VK.inner_gradOp]
    have hgx := norm_nonneg (γ (kapK k) x)
    have hgy := norm_nonneg (γ (kapK k) y)
    have hmx := norm_nonneg (ι (kapK k) x)
    have hmy := norm_nonneg (ι (kapK k) y)
    have ha := abs_nonneg (l - LC)
    have t1 : ‖(((LC / l : ℝ) : ℂ) - 1) * inner ℂ (γ (kapK k) y) (γ (kapK k) x)‖ ≤
        |l - LC| / l * ‖γ (kapK k) x‖ * ‖γ (kapK k) y‖ := by
      rw [norm_mul, norm_coef_grad hlpos]
      calc |l - LC| / l * ‖inner ℂ (γ (kapK k) y) (γ (kapK k) x)‖
          ≤ |l - LC| / l * (‖γ (kapK k) y‖ * ‖γ (kapK k) x‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (div_nonneg ha hlpos.le)
        _ = |l - LC| / l * ‖γ (kapK k) x‖ * ‖γ (kapK k) y‖ := by ring
    have t3 : ‖(LC : ℂ) * inner ℂ y ((baseTransportK (kapK k) l - baseTransportK (kapK k) LC) x)‖ ≤
        0.32 * |l - LC| * ‖ι (kapK k) x‖ * ‖γ (kapK k) y‖ := by
      rw [norm_mul, hLn]
      have a := baseChangeK (kapK k) hP hlc x y
      have hLC0 : LC ≠ 0 := by linarith
      calc LC * ‖inner ℂ y ((baseTransportK (kapK k) l - baseTransportK (kapK k) LC) x)‖
          ≤ LC * (0.304937 * |l - LC| / LC * ‖γ (kapK k) y‖ * ‖ι (kapK k) x‖) :=
            mul_le_mul_of_nonneg_left a LC_nonneg
        _ = 0.304937 * |l - LC| * (‖ι (kapK k) x‖ * ‖γ (kapK k) y‖) := by
            field_simp
        _ ≤ 0.32 * |l - LC| * (‖ι (kapK k) x‖ * ‖γ (kapK k) y‖) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hmx hgy)
        _ = _ := by ring
    have t5 : ‖(LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ ho B hBo x)‖ ≤
        LC * 0.000002 * ‖ι (kapK k) x‖ * ‖γ (kapK k) y‖ := by
      rw [norm_mul, hLn]
      have a := outerK_bound (kapK k) hs ho hBo x y
      calc LC * ‖inner ℂ y (VK.transOp (kapK k) _ ho B hBo x)‖
          ≤ LC * (0.000002 * ‖γ (kapK k) y‖ * ‖ι (kapK k) x‖) := mul_le_mul_of_nonneg_left a LC_nonneg
        _ = _ := by ring
    set a₁ := (((LC / l : ℝ) : ℂ) - 1) * inner ℂ (γ (kapK k) y) (γ (kapK k) x)
    set a₃ := (LC : ℂ) * inner ℂ y ((baseTransportK (kapK k) l - baseTransportK (kapK k) LC) x)
    set a₅ := (LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ ho B hBo x)
    have n1 := norm_add_le (a₁ + a₃) a₅
    have n2 := norm_add_le a₁ a₃
    simp only [gK, mK]
    nlinarith [t1, t3, t5, mul_nonneg hmx hmy]

lemma norm_dRotK_sq (k : ℕ) : ‖dRotK k‖ ^ 2 = 1 + rotDelta k ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [dRotK]
  ring

lemma rotDelta_nonneg (k : ℕ) : 0 ≤ rotDelta k := by
  unfold rotDelta
  split <;> norm_num

/-- δ_k·(.00251k) ≤ .00166 for 2 ≤ k ≤ 11 (tightest at k = 11: ≈ .0016518). -/
lemma rotDelta_shift_le {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 12) :
    rotDelta k * (0.00251 * (k : ℝ)) ≤ 0.00166 := by
  interval_cases k <;> norm_num [rotDelta]

/-- **The reserve inequalities at k = 2…11** with θ = .009: ‖d‖D' + θ ≤ .0099 and
‖d‖²W²/(4θ) + ‖d‖·0 + |Im d|·|s| ≤ .0039, for |s| ≤ .00251k. -/
lemma low_reserves {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 12) {l : ℝ} (hl : l ∈ Set.Ioo 23.4639607 23.4639762)
    {s : ℝ} (hsb : |s| ≤ 0.00251 * k) :
    ‖dRotK k‖ * (|l - LC| / l) + 0.009 ≤ 0.0099 ∧
    ‖dRotK k‖ ^ 2 * (0.32 * |l - LC| + LC * 0.000002) ^ 2 / (4 * 0.009) + ‖dRotK k‖ * 0 +
      |(dRotK k).im| * |s| ≤ 0.0039 := by
  obtain ⟨hl1, hl2⟩ := hl
  have hLa : (23.46499 : ℝ) < LC := by norm_num [LC]
  have hLb : LC < (23.46501 : ℝ) := by norm_num [LC]
  have hlpos : 0 < l := by linarith
  have hab : |l - LC| ≤ 0.00105 := abs_le.2 ⟨by linarith, by linarith⟩
  have ha0 := abs_nonneg (l - LC)
  have hd2 : ‖dRotK k‖ ^ 2 ≤ 1.0018 ^ 2 := by
    rw [norm_dRotK_sq]; exact (sep_low k hk2 hk).1.le
  have hd0 := norm_nonneg (dRotK k)
  have hd : ‖dRotK k‖ ≤ 1.0018 :=
    (pow_le_pow_iff_left₀ hd0 (by norm_num) (by norm_num)).1 hd2
  have him : |(dRotK k).im| = rotDelta k := by
    simp [dRotK, abs_of_nonneg (rotDelta_nonneg k)]
  have hδ0 := rotDelta_nonneg k
  constructor
  · have hD : |l - LC| / l ≤ 0.00105 / 23.46 :=
      div_le_div₀ (by norm_num) hab (by norm_num) (by linarith)
    have hD0 : 0 ≤ |l - LC| / l := div_nonneg ha0 hlpos.le
    calc ‖dRotK k‖ * (|l - LC| / l) + 0.009 ≤ 1.0018 * (0.00105 / 23.46) + 0.009 := by gcongr
      _ ≤ 0.0099 := by norm_num
  · have hW0 : 0 ≤ 0.32 * |l - LC| + LC * 0.000002 := by positivity
    have hW : 0.32 * |l - LC| + LC * 0.000002 ≤ 0.32 * 0.00105 + 23.46501 * 0.000002 := by linarith
    have hs0 := abs_nonneg s
    have hsh := rotDelta_shift_le hk2 hk
    rw [him]
    calc ‖dRotK k‖ ^ 2 * (0.32 * |l - LC| + LC * 0.000002) ^ 2 / (4 * 0.009) + ‖dRotK k‖ * 0 +
          rotDelta k * |s|
        ≤ 1.0018 ^ 2 * (0.32 * 0.00105 + 23.46501 * 0.000002) ^ 2 / (4 * 0.009) + 1.0018 * 0 +
          rotDelta k * (0.00251 * k) := by gcongr
      _ ≤ 1.0018 ^ 2 * (0.32 * 0.00105 + 23.46501 * 0.000002) ^ 2 / (4 * 0.009) + 1.0018 * 0 +
          0.00166 := by linarith
      _ ≤ 0.0039 := by norm_num

/-- **`low` from the centre statement** (all clauses except the kernel clause), for 2 ≤ k ≤ 11, l in the crossing
interval, Re z(l) = 0, |λ_c/l·Im z(l) − 8.5561| < .00251 (`tracked_band`, JetRoot.lean l. 59–61), L = `UKz z gs k l`,
with B = `centreK k`, g = `gK k`, m = `mK k`, r = `rK k`, ω = `omK k` of `low_compare_exists`. -/
theorem low_of_core {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (z : ℝ → ℂ) (gs : ℝ → Point → Idx → ℝ) {φ : Point → Idx → ℝ} {l : ℝ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hz : (z l).re = 0)
    (hν : |LC / l * (z l).im - 8.5561| < 0.00251)
    (hs : SteadyCmp (gs l) φ) (hP : BaseChangeCertified)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 12) (hC : lowCore St k) :
    ∃ (n : ℕ) (B : HSK k →L[ℂ] HSK k) (Λ : HSK k →L[ℂ] EuclideanSpace ℂ (Fin n))
      (P : HSK k →L[ℂ] St) (g m : HSK k → ℝ) (d : ℂ) (r ω : ℝ),
      0.1868 * k ≤ r ∧ |(k : ℝ) * 8.5561 - ω| ≤ 0.000001 * k ∧
      (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / r) ∧
      (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta k : ℂ) * Complex.I ∧
      (∀ w, ∃ z' : ℂ, ‖z'‖ ≤ LC*0.0000002*64.75 * ‖w‖^2 ∧
        ((5404319552844595/18014398509481984:ℝ)-rotGamma k)*‖w‖^2 ≤
          (d * (inner ℂ w (UKz z gs k l w) + z')).re + ‖Λ w‖^2) ∧
      (∀ x y, ‖inner ℂ y ((UKz z gs k l - B) x)‖ ≤
        |l - LC| / l * g x * g y + LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ +
        (0.32 * |l - LC| + LC * 0.000002) * m x * g y +
          |(k : ℝ) * (LC / l * (z l).im) - ω| * m x * m y) ∧
      (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
         (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → HSK k)
         (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
        (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
        (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
          ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
          ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
        (∀ x, 0 ≤ (inner ℂ x (((max (rotUpper k true) (rotUpper k false)-e : ℝ) •
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)) := by
  obtain ⟨n, Λ, P, hPn, hcore, hfac⟩ := hC
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := low_side hk2 hk
  obtain ⟨R₁, R₂, hA, hR₁, hR₂⟩ := low_split z gs hl hs hP hz hk2 hk
  set s : ℝ := (k : ℝ) * (LC / l * (z l).im) - 8.5561 * k with hsdef
  have hsb : |s| ≤ 0.00251 * k := by
    have e : s = (k : ℝ) * (LC / l * (z l).im - 8.5561) := by rw [hsdef]; ring
    rw [e, abs_mul, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right hν.le (Nat.cast_nonneg k)
  obtain ⟨hlg, hlm⟩ := low_reserves hk2 hk hl hsb
  have hN : ∀ w : HSK k, inner ℂ w (massOp (kapK k) w) = ((mK k w ^ 2 : ℝ) : ℂ) := fun w => by
    rw [VK.inner_massOp, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have hlow := Centre.lower_of_centre_imag (centreK k) (UKz z gs k l) R₁ R₂ (massOp (kapK k)) s hA Λ
    (gK k) (mK k) h5 h6 hN (dRotK k) (θ := 0.009) (lg := 0.0099) (lm := 0.0039) (by norm_num)
    (Centre.diag_of_bilin R₁ hR₁) hR₂ hlg hlm hcore
  refine ⟨n, centreK k, Λ, P, gK k, mK k, dRotK k, rK k, omK k, h1, h2, hPn, h3, h4, h5, h6, rfl,
    hlow, fun x y => low_compare z gs hl hs hP hz hk2 hk x y, hfac⟩

end Freq
end Karman.Wake

#print axioms Karman.Wake.Freq.low_split
#print axioms Karman.Wake.Freq.low_reserves
#print axioms Karman.Wake.Freq.low_of_core
