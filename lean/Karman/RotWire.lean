import Karman.LowWire
import Karman.HighFormEq

/-! # `rotated` (k = 12) from one centre statement

Spec `notes/lean/rot-wire-spec.md`. The k = 12 analogue of `low_of_core` (LowWire.lean): `rotCore St` is one
statement about the fixed operator `centreK 12` (FreqPencil.lean): its rotated lower form with the constant
(8106479329266893/18014398509481984 − rotGamma 12) of `rotated` (Main.lean l. 343–358) and the k = 12 reserves
.0099‖γ w‖² + .0079‖ι w‖² (the separation program's gl = .010, loss = .008 of `cells.py:parameters(12)`, cut by 1e-4
to absorb the program's doubles against Lean's decimals, `notes/lean/low-rotated-plan.md`), the
factorisation clause of `rotated`, and a nonzero vector in the target of Λ. With V = jetV (kapK 12) ∘ reflectJet,
`highForm_eq_ukz` (HighFormEq.lean) turns `highForm` into Re(d₁₂⟨w, UKz w⟩), `rotated_embed` gives the embedding
clause, and the split UKz − centreK 12 = R₁ + R₂ + (s·i)𝒩 (`rot_split_gen`, the proof of `low_split` with the L⁴
constant as a parameter) with `lower_of_centre_imag` (θ = .009) gives the lower-form clause.

Constants. R₁ = λ_c𝒯(1_{r<1600}φ) is bounded by λ_c·2e-7·66.5·cL4(κ₁₂) ≤ λ_c·2e-7·31 (`cL4_kapK_twelve`; the 31 is
`sep_twelve`'s 8κ₁₂·31⁴ > 66.5⁴, and in fact 66.5·cL4(κ₁₂) ≈ 23.1); the remainder r = Re(d₁₂ z') has
|r| ≤ ‖d₁₂‖·λ_c·2e-7·31‖w‖² and ‖d₁₂‖ = √(1 + δ₁₂²) ≈ 1.01399 ≤ 1.014. Reserves: ‖d‖D' + θ ≈ .009045 ≤ .0099;
‖d‖²W²/(4θ) + δ₁₂|s| ≈ 4.2e-6 + .0050549 ≤ .0079, with |s| ≤ .00251·12 from the band |λ_c/l·Im z − 8.5561| < .00251.
-/

noncomputable section
namespace Karman.Wake
namespace Freq
open MeasureTheory VK HF

/-- **The centre statement at k = 12.** A nonzero vector in the target of Λ, ‖P‖ ≤ 1, the rotated lower form of
`centreK 12` with the constant of `rotated` and the reserves .0099, .0079, and the factorisation clause of `rotated`
(Main.lean l. 354–358). -/
def rotCore (St : Type) [NormedAddCommGroup St] [InnerProductSpace ℂ St] : Prop :=
  ∃ (n : ℕ) (Λ : HSK 12 →L[ℂ] EuclideanSpace ℂ (Fin n)) (P : HSK 12 →L[ℂ] St),
    (∃ x : EuclideanSpace ℂ (Fin n), x ≠ 0) ∧
    (∀ v, ‖P v‖ ≤ ‖v‖) ∧
    (∀ w, ((8106479329266893/18014398509481984:ℝ) - rotGamma 12) * ‖w‖ ^ 2 + 0.0099 * gK 12 w ^ 2 +
        0.0079 * mK 12 w ^ 2 ≤ (dRotK 12 * inner ℂ w (centreK 12 w)).re + ‖Λ w‖ ^ 2) ∧
    (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
       (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
      (∀ x y w, inner ℂ x (Λ w) = inner ℂ (T x y) (P w)) ∧
      (∀ x y, ‖T x y‖^2 ≤
        ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
      (∀ x, 0 ≤ (inner ℂ x (((max (rotUpper 12 true) (rotUpper 12 false)-e : ℝ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))

/-- 66.5·cL4(κ₁₂) = 66.5·(8κ₁₂)^{-1/4} ≤ 31 (≈ 23.1). -/
lemma cL4_kapK_twelve : 66.5 * L4.cL4 (kapK 12) ≤ 31 := by
  have hc : L4.cL4 (kapK 12) ^ 4 = (8 * kapK 12)⁻¹ := L4.cL4_pow (kapK 12)
  have h0 : 0 ≤ L4.cL4 (kapK 12) := L4.cL4_nonneg (kapK 12)
  have hk : kapK 12 = rotKappa 12 := kapK_eq (by norm_num) (by norm_num)
  have h4 : (66.5 * L4.cL4 (kapK 12)) ^ 4 ≤ (31 : ℝ) ^ 4 := by
    rw [mul_pow, hc, hk]; norm_num [rotKappa]
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h4

/-- **Split form of the frequency-k operator, with the L⁴ constant as a parameter.** The proof of `low_split`
(LowWire.lean), whose hypothesis k < 12 enters only through `cL4_kapK_le`: if 66.5·cL4(κ_k) ≤ c₄ then
`UKz z gs k l = centreK k + R₁ + R₂ + (s·i)𝒩` with ‖⟨w, R₁ v⟩‖ ≤ λ_c·2e-7·c₄‖v‖‖w‖. -/
theorem rot_split_gen (z : ℝ → ℂ) (gs : ℝ → Point → Idx → ℝ) {φ : Point → Idx → ℝ} {l : ℝ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hs : SteadyCmp (gs l) φ) (hP : BaseChangeCertified)
    (hz : (z l).re = 0) {k : ℕ} {c4 : ℝ} (hc : 66.5 * L4.cL4 (kapK k) ≤ c4) :
    ∃ R₁ R₂ : HSK k →L[ℂ] HSK k,
      UKz z gs k l = centreK k + R₁ + R₂ +
        ((((k : ℝ) * (LC / l * (z l).im) - 8.5561 * k : ℝ) : ℂ) * Complex.I) • massOp (kapK k) ∧
      (∀ v w, ‖inner ℂ w (R₁ v)‖ ≤ LC * 0.0000002 * c4 * ‖v‖ * ‖w‖) ∧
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
    have hv := norm_nonneg v
    have hw := norm_nonneg w
    calc LC * ‖inner ℂ w (VK.transOp (kapK k) _ hi B hBi v)‖
        ≤ LC * ((66.5 * 0.0000002) * L4.cL4 (kapK k) * ‖w‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left a LC_nonneg
      _ = LC * 0.0000002 * (66.5 * L4.cL4 (kapK k)) * (‖v‖ * ‖w‖) := by ring
      _ ≤ LC * 0.0000002 * c4 * (‖v‖ * ‖w‖) :=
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

/-- ‖d₁₂‖ = √(1 + δ₁₂²) ≤ 1.014 (≈ 1.01399). -/
lemma norm_dRotK_twelve : ‖dRotK 12‖ ≤ 1.014 := by
  have hd2 : ‖dRotK 12‖ ^ 2 ≤ 1.014 ^ 2 := by
    rw [norm_dRotK_sq]; norm_num [rotDelta]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 hd2

/-- δ₁₂·(.00251·12) ≤ .00506 (≈ .0050549). -/
lemma rotDelta_shift_twelve : rotDelta 12 * (0.00251 * ((12 : ℕ) : ℝ)) ≤ 0.00506 := by
  norm_num [rotDelta]

/-- **The reserve inequalities at k = 12** with θ = .009: ‖d‖D' + θ ≤ .0099 and
‖d‖²W²/(4θ) + ‖d‖·0 + |Im d|·|s| ≤ .0079, for |s| ≤ .00251·12. -/
lemma rot_reserves {l : ℝ} (hl : l ∈ Set.Ioo 23.4639607 23.4639762)
    {s : ℝ} (hsb : |s| ≤ 0.00251 * ((12 : ℕ) : ℝ)) :
    ‖dRotK 12‖ * (|l - LC| / l) + 0.009 ≤ 0.0099 ∧
    ‖dRotK 12‖ ^ 2 * (0.32 * |l - LC| + LC * 0.000002) ^ 2 / (4 * 0.009) + ‖dRotK 12‖ * 0 +
      |(dRotK 12).im| * |s| ≤ 0.0079 := by
  obtain ⟨hl1, hl2⟩ := hl
  have hLa : (23.46499 : ℝ) < LC := by norm_num [LC]
  have hLb : LC < (23.46501 : ℝ) := by norm_num [LC]
  have hlpos : 0 < l := by linarith
  have hab : |l - LC| ≤ 0.00105 := abs_le.2 ⟨by linarith, by linarith⟩
  have ha0 := abs_nonneg (l - LC)
  have hd := norm_dRotK_twelve
  have hd0 := norm_nonneg (dRotK 12)
  have him : |(dRotK 12).im| = rotDelta 12 := by
    simp [dRotK, abs_of_nonneg (rotDelta_nonneg 12)]
  have hδ0 := rotDelta_nonneg 12
  constructor
  · have hD : |l - LC| / l ≤ 0.00105 / 23.46 :=
      div_le_div₀ (by norm_num) hab (by norm_num) (by linarith)
    have hD0 : 0 ≤ |l - LC| / l := div_nonneg ha0 hlpos.le
    calc ‖dRotK 12‖ * (|l - LC| / l) + 0.009 ≤ 1.014 * (0.00105 / 23.46) + 0.009 := by gcongr
      _ ≤ 0.0099 := by norm_num
  · have hW0 : 0 ≤ 0.32 * |l - LC| + LC * 0.000002 := by positivity
    have hW : 0.32 * |l - LC| + LC * 0.000002 ≤ 0.32 * 0.00105 + 23.46501 * 0.000002 := by linarith
    have hs0 := abs_nonneg s
    have hsh := rotDelta_shift_twelve
    rw [him]
    calc ‖dRotK 12‖ ^ 2 * (0.32 * |l - LC| + LC * 0.000002) ^ 2 / (4 * 0.009) + ‖dRotK 12‖ * 0 +
          rotDelta 12 * |s|
        ≤ 1.014 ^ 2 * (0.32 * 0.00105 + 23.46501 * 0.000002) ^ 2 / (4 * 0.009) + 1.014 * 0 +
          rotDelta 12 * (0.00251 * ((12 : ℕ) : ℝ)) := by gcongr
      _ ≤ 1.014 ^ 2 * (0.32 * 0.00105 + 23.46501 * 0.000002) ^ 2 / (4 * 0.009) + 1.014 * 0 +
          0.00506 := by linarith
      _ ≤ 0.0079 := by norm_num

/-- **`rotated` from the centre statement**, for l in the crossing interval, Re z(l) = 0,
|λ_c/l·Im z(l) − 8.5561| < .00251 (the band; Main's `rotated` lacks it today), the steady correction of the given
velocity u with `SteadyCmp`, `BaseChangeCertified`, `Derivatives u`, `Solenoidal u`: the body of Main.lean's
binder `rotated` (l. 344–358) with HS 12 := HSK 12, u in place of `(wakeFlow o F raw outside l).vel` and z l in
place of `tracked (movingScalar realP) l`; the witness is V = jetV (kapK 12) ∘ reflectJet. -/
theorem rotated_of_core {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (z : ℝ → ℂ) {u : Jet ℝ} {φ : Point → Idx → ℝ} {l : ℝ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hz : (z l).re = 0)
    (hν : |LC / l * (z l).im - 8.5561| < 0.00251)
    (hs : SteadyCmp (correction l u) φ) (hP : BaseChangeCertified)
    (hu : Derivatives u) (hsol : Solenoidal u) (hC : rotCore St) :
    ∃ (V : Jet ℂ → HSK 12) (n : ℕ) (Λ : HSK 12 →L[ℂ] EuclideanSpace ℂ (Fin n))
        (P : HSK 12 →L[ℂ] St), (∃ x : EuclideanSpace ℂ (Fin n), x ≠ 0) ∧
      (∃ C : ℝ, ∀ v, Z v → lpNorm v.u 2 dx ≤ C * ‖V v‖) ∧ (∀ v, ‖P v‖ ≤ ‖v‖) ∧
      (∀ v, Z v → ∃ r : ℝ, r ≤ 1.014*(LC*0.0000002*31)*‖V v‖^2 ∧
        ((8106479329266893/18014398509481984:ℝ) - rotGamma 12)*‖V v‖^2 ≤
          highForm l u (z l) (rotDelta 12) 12 v + ‖Λ (V v)‖^2 + r) ∧
      (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
         (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
        (∀ x y w, inner ℂ x (Λ w) = inner ℂ (T x y) (P w)) ∧
        (∀ x y, ‖T x y‖^2 ≤
          ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
        (∀ x, 0 ≤ (inner ℂ x (((max (rotUpper 12 true) (rotUpper 12 false)-e : ℝ) •
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)) := by
  obtain ⟨n, Λ, P, hx, hPn, hcore, hfac⟩ := hC
  have hl0 : l ≠ 0 := by obtain ⟨h1, -⟩ := hl; intro h; rw [h] at h1; norm_num at h1
  let gs : ℝ → Point → Idx → ℝ := fun _ => correction l u
  obtain ⟨R₁, R₂, hA, hR₁, hR₂⟩ := rot_split_gen z gs hl hs hP hz cL4_kapK_twelve
  set s : ℝ := ((12 : ℕ) : ℝ) * (LC / l * (z l).im) - 8.5561 * ((12 : ℕ) : ℝ) with hsdef
  have hsb : |s| ≤ 0.00251 * ((12 : ℕ) : ℝ) := by
    have e : s = ((12 : ℕ) : ℝ) * (LC / l * (z l).im - 8.5561) := by rw [hsdef]; ring
    rw [e, abs_mul, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right hν.le (Nat.cast_nonneg 12)
  obtain ⟨hlg, hlm⟩ := rot_reserves hl hsb
  have hN : ∀ w : HSK 12, inner ℂ w (massOp (kapK 12) w) = ((mK 12 w ^ 2 : ℝ) : ℂ) := fun w => by
    rw [VK.inner_massOp, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have hlow := Centre.lower_of_centre_imag (centreK 12) (UKz z gs 12 l) R₁ R₂ (massOp (kapK 12)) s hA Λ
    (gK 12) (mK 12) (fun v => norm_nonneg _) (fun v => norm_nonneg _) hN (dRotK 12) (θ := 0.009)
    (lg := 0.0099) (lm := 0.0079) (by norm_num) (Centre.diag_of_bilin R₁ hR₁) hR₂ hlg hlm hcore
  refine ⟨fun v => jetV (kapK 12) (reflectJet v), n, Λ, P, hx, rotated_embed (kapK 12), hPn, ?_, hfac⟩
  intro v hv
  set w : HSK 12 := jetV (kapK 12) (reflectJet v) with hwdef
  obtain ⟨z', hz'n, hz'⟩ := hlow w
  refine ⟨(dRotK 12 * z').re, ?_, ?_⟩
  · have hw2 := sq_nonneg ‖w‖
    calc (dRotK 12 * z').re ≤ ‖dRotK 12 * z'‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ = ‖dRotK 12‖ * ‖z'‖ := norm_mul _ _
      _ ≤ 1.014 * (LC * 0.0000002 * 31 * ‖w‖ ^ 2) :=
          mul_le_mul norm_dRotK_twelve hz'n (norm_nonneg _) (by norm_num)
      _ = 1.014*(LC*0.0000002*31)*‖w‖^2 := by ring
  · have hf := highForm_eq_ukz z gs hl0 rfl hv hu hsol hs (rotDelta 12) 12
    have hsplit : (dRotK 12 * (inner ℂ w (UKz z gs 12 l w) + z')).re =
        ((1 - (rotDelta 12 : ℂ) * Complex.I) * inner ℂ w (UKz z gs 12 l w)).re + (dRotK 12 * z').re := by
      rw [mul_add, Complex.add_re]
    rw [hf]
    linarith

end Freq
end Karman.Wake

#print axioms Karman.Wake.Freq.cL4_kapK_twelve
#print axioms Karman.Wake.Freq.rot_split_gen
#print axioms Karman.Wake.Freq.rot_reserves
#print axioms Karman.Wake.Freq.rotated_of_core
