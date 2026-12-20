import Karman.LowDischarge
import Karman.LowCells

/-! # The k = 2 … 11 cores on the program's own operator

The separation programs certify the factorisation clause for the operator with the program's frequency, the double
ω_P(k) = k·fl(8.5561) (`LowCells.omP`, `cells.py:21`, `separation.py:22`), not for Lean's `centreK k`, which carries the
decimal 8.5561k; the two differ by (ω_P − 8.5561k)·i·𝒩, ω_P − 8.5561k ≈ 7·10⁻¹⁶·k. The factorisation clause has no
reserve to absorb that, but Main's `low` lets ω be chosen with |8.5561k − ω| ≤ 10⁻⁶k and B be any operator compared
with the pencil through ω. So:

* `centreKP k` = 𝒦 + ω_P i 𝒩 + λ_c 𝒯(e₁ + C(λ_c)), the operator of the separation records;
* `lowCoreP St k`: `lowCore`'s lower clause (on `centreK k`, where the cell records already absorb the gap in the
  mass reserve, `lowCore_lower_of_records`) and its factorisation clause on `centreKP k`;
* `low_compareP`: the comparison clause of `low` for B = `centreKP k`, ω = ω_P (as `low_compare`, the mass coefficient
  k(λ_c/l)Im z − ω_P);
* `low_of_coreP`, `low_dischargeP`: Main's `low` from `lowCoreP` (B = `centreKP k`, ω = ω_P), as `low_of_core`,
  `low_discharge`. The lower form of the pencil still comes from the lower clause on `centreK k`.

Designs compared: (i) rejected, keep B = `centreK k` and absorb (ω_P − 8.5561k)i𝒩 into T (needs a reserve in the
record's upper bound, which is pinned exactly); (ii) adopted, B = `centreKP k` and ω = ω_P in `low`, whose
comparison clause takes the exact mass coefficient.
-/

noncomputable section
namespace Karman.Wake
namespace Freq
open MeasureTheory VK

/-- **The operator of the separation records**: 𝒦 + ω_P(k)·i·𝒩 + λ_c 𝒯(e₁ + C(λ_c)) on `HSK k`. -/
def centreKP (k : ℕ) : HSK k →L[ℂ] HSK k :=
  gradOp (kapK k) + (((LowCells.omP k : ℝ) : ℂ) * Complex.I) • massOp (kapK k) +
    (LC : ℂ) • baseTransportK (kapK k) LC

/-- **The centre statement at frequency k on the program's operator**: `lowCore`'s lower clause (on `centreK k`) and
its factorisation clause on `centreKP k`. -/
def lowCoreP (St : Type) [NormedAddCommGroup St] [InnerProductSpace ℂ St] (k : ℕ) : Prop :=
  ∃ (n : ℕ) (Λ : HSK k →L[ℂ] EuclideanSpace ℂ (Fin n)) (P : HSK k →L[ℂ] St),
    (∀ v, ‖P v‖ ≤ ‖v‖) ∧
    (∀ w, ((5404319552844595/18014398509481984:ℝ) - rotGamma k) * ‖w‖ ^ 2 + 0.0099 * gK k w ^ 2 +
        0.0039 * mK k w ^ 2 ≤ (dRotK k * inner ℂ w (centreK k w)).re + ‖Λ w‖ ^ 2) ∧
    (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
       (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → HSK k)
       (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
      (∀ x y w, inner ℂ x (Λ w) - inner ℂ (centreKP k (v x y)) w = inner ℂ (T x y) (P w)) ∧
      (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * mK k (v x y))^2 ≤
        ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
      (∀ x, 0 ≤ (inner ℂ x (((max (rotUpper k true) (rotUpper k false)-e : ℝ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))

lemma norm_coef_mass_gen {l ω : ℝ} {k : ℕ} {z : ℂ} (hz : z.re = 0) :
    ‖((LC / l : ℝ) : ℂ) * k * z - ((ω : ℝ) : ℂ) * Complex.I‖ = |(k : ℝ) * (LC / l * z.im) - ω| := by
  have e : ((LC / l : ℝ) : ℂ) * k * z - ((ω : ℝ) : ℂ) * Complex.I =
      (((k : ℝ) * (LC / l * z.im) - ω : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hz]
    · simp [hz]; ring
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- |8.5561k − ω_P(k)| ≤ 10⁻⁶k. -/
lemma omP_close (k : ℕ) : |(k : ℝ) * 8.5561 - LowCells.omP k| ≤ 0.000001 * k := by
  have e : (k : ℝ) * 8.5561 - LowCells.omP k = (k : ℝ) * (8.5561 - LowCells.freqP) := by
    unfold LowCells.omP; ring
  have h : |(8.5561 : ℝ) - LowCells.freqP| ≤ 0.000001 := by
    unfold LowCells.freqP; rw [abs_le]; constructor <;> norm_num
  rw [e, abs_mul, Nat.abs_cast, mul_comm]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)

/-- **The comparison clause of `low` for B = `centreKP k` and ω = ω_P(k).** -/
theorem low_compareP (z : ℝ → ℂ) (g : ℝ → Point → Idx → ℝ) {φ : Point → Idx → ℝ} {l : ℝ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hs : SteadyCmp (g l) φ) (hP : BaseChangeCertified)
    (hz : (z l).re = 0) {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 12) (x y : HSK k) :
    ‖inner ℂ y ((UKz z g k l - centreKP k) x)‖ ≤
      |l - LC| / l * gK k x * gK k y + LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ +
      (0.32 * |l - LC| + LC * 0.000002) * mK k x * gK k y +
        |(k : ℝ) * (LC / l * (z l).im) - LowCells.omP k| * mK k x * mK k y := by
  simp only [gK, mK]
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨hL1, hL2⟩ := LC_gt
  have hlpos : 0 < l := by linarith
  have hlc : |l - LC| ≤ 0.04 := abs_le.2 ⟨by linarith, by linarith⟩
  have hLn : ‖(LC : ℂ)‖ = LC := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  obtain ⟨hi, ho, B, hBi, hBo, hsplit⟩ := steadyK_split (kapK k) hs
  have hdiff : UKz z g k l - centreKP k =
      (((LC / l : ℝ) : ℂ) - 1) • gradOp (kapK k) +
      (((LC / l : ℝ) : ℂ) * k * z l - ((LowCells.omP k : ℝ) : ℂ) * Complex.I) • massOp (kapK k) +
      (LC : ℂ) • (baseTransportK (kapK k) l - baseTransportK (kapK k) LC) +
      (LC : ℂ) • VK.transOp (kapK k) _ hi B hBi + (LC : ℂ) • VK.transOp (kapK k) _ ho B hBo := by
    rw [UKz, centreKP, hsplit]
    module
  have hexp : inner ℂ y ((UKz z g k l - centreKP k) x) =
      (((LC / l : ℝ) : ℂ) - 1) * inner ℂ (γ (kapK k) y) (γ (kapK k) x) +
      (((LC / l : ℝ) : ℂ) * k * z l - ((LowCells.omP k : ℝ) : ℂ) * Complex.I) *
        inner ℂ (ι (kapK k) y) (ι (kapK k) x) +
      (LC : ℂ) * inner ℂ y ((baseTransportK (kapK k) l - baseTransportK (kapK k) LC) x) +
      (LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ hi B hBi x) +
      (LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ ho B hBo x) := by
    rw [hdiff]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
      inner_smul_right, VK.inner_gradOp, VK.inner_massOp]
  rw [hexp]
  have hgx := norm_nonneg (γ (kapK k) x)
  have hgy := norm_nonneg (γ (kapK k) y)
  have hmx := norm_nonneg (ι (kapK k) x)
  have hmy := norm_nonneg (ι (kapK k) y)
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have ha := abs_nonneg (l - LC)
  have t1 : ‖(((LC / l : ℝ) : ℂ) - 1) * inner ℂ (γ (kapK k) y) (γ (kapK k) x)‖ ≤
      |l - LC| / l * ‖γ (kapK k) x‖ * ‖γ (kapK k) y‖ := by
    rw [norm_mul, norm_coef_grad hlpos]
    calc |l - LC| / l * ‖inner ℂ (γ (kapK k) y) (γ (kapK k) x)‖
        ≤ |l - LC| / l * (‖γ (kapK k) y‖ * ‖γ (kapK k) x‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (div_nonneg ha hlpos.le)
      _ = |l - LC| / l * ‖γ (kapK k) x‖ * ‖γ (kapK k) y‖ := by ring
  have t2 : ‖(((LC / l : ℝ) : ℂ) * k * z l - ((LowCells.omP k : ℝ) : ℂ) * Complex.I) *
        inner ℂ (ι (kapK k) y) (ι (kapK k) x)‖ ≤
      |(k : ℝ) * (LC / l * (z l).im) - LowCells.omP k| * ‖ι (kapK k) x‖ * ‖ι (kapK k) y‖ := by
    rw [norm_mul, norm_coef_mass_gen hz]
    calc |(k : ℝ) * (LC / l * (z l).im) - LowCells.omP k| * ‖inner ℂ (ι (kapK k) y) (ι (kapK k) x)‖
        ≤ |(k : ℝ) * (LC / l * (z l).im) - LowCells.omP k| * (‖ι (kapK k) y‖ * ‖ι (kapK k) x‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
      _ = _ := by ring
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
  have t4 : ‖(LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ hi B hBi x)‖ ≤
      LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ := by
    rw [norm_mul, hLn]
    have a := innerK_bound (kapK k) hs hi hBi x y
    have hc := cL4_kapK_le hk2 (by omega)
    have hc0 := L4.cL4_nonneg (kapK k)
    calc LC * ‖inner ℂ y (VK.transOp (kapK k) _ hi B hBi x)‖
        ≤ LC * ((66.5 * 0.0000002) * L4.cL4 (kapK k) * ‖y‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left a LC_nonneg
      _ = LC * 0.0000002 * (66.5 * L4.cL4 (kapK k)) * (‖x‖ * ‖y‖) := by ring
      _ ≤ LC * 0.0000002 * 64.75 * (‖x‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc (mul_nonneg LC_nonneg (by norm_num))) (mul_nonneg hx hy)
      _ = _ := by ring
  have t5 : ‖(LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ ho B hBo x)‖ ≤
      LC * 0.000002 * ‖ι (kapK k) x‖ * ‖γ (kapK k) y‖ := by
    rw [norm_mul, hLn]
    have a := outerK_bound (kapK k) hs ho hBo x y
    calc LC * ‖inner ℂ y (VK.transOp (kapK k) _ ho B hBo x)‖
        ≤ LC * (0.000002 * ‖γ (kapK k) y‖ * ‖ι (kapK k) x‖) := mul_le_mul_of_nonneg_left a LC_nonneg
      _ = _ := by ring
  set a₁ := (((LC / l : ℝ) : ℂ) - 1) * inner ℂ (γ (kapK k) y) (γ (kapK k) x)
  set a₂ := (((LC / l : ℝ) : ℂ) * k * z l - ((LowCells.omP k : ℝ) : ℂ) * Complex.I) *
    inner ℂ (ι (kapK k) y) (ι (kapK k) x)
  set a₃ := (LC : ℂ) * inner ℂ y ((baseTransportK (kapK k) l - baseTransportK (kapK k) LC) x)
  set a₄ := (LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ hi B hBi x)
  set a₅ := (LC : ℂ) * inner ℂ y (VK.transOp (kapK k) _ ho B hBo x)
  have n1 := norm_add_le (a₁ + a₂ + a₃ + a₄) a₅
  have n2 := norm_add_le (a₁ + a₂ + a₃) a₄
  have n3 := norm_add_le (a₁ + a₂) a₃
  have n4 := norm_add_le a₁ a₂
  linarith [t1, t2, t3, t4, t5]


/-- **`low` from `lowCoreP`** (all clauses except the kernel clause), B = `centreKP k`, ω = ω_P(k). -/
theorem low_of_coreP {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (z : ℝ → ℂ) (gs : ℝ → Point → Idx → ℝ) {φ : Point → Idx → ℝ} {l : ℝ}
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hz : (z l).re = 0)
    (hν : |LC / l * (z l).im - 8.5561| < 0.00251)
    (hs : SteadyCmp (gs l) φ) (hP : BaseChangeCertified)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 12) (hC : lowCoreP St k) :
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
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := low_side hk2 hk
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
  refine ⟨n, centreKP k, Λ, P, gK k, mK k, dRotK k, rK k, LowCells.omP k, h1, omP_close k, hPn, h3, h4, h5, h6,
    rfl, hlow, fun x y => low_compareP z gs hl hs hP hz hk2 hk x y, hfac⟩

/-- **`low` from the centre statements on the program's operator and the kernel clause** (`low_discharge` with
`lowCoreP`). -/
theorem low_dischargeP {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (z : ℝ → ℂ) (gs : ℝ → Point → Idx → ℝ) (u : ℝ → Jet ℝ)
    (hs : ∀ l ∈ Set.Ioo 23.4639607 23.4639762, ∃ φ, SteadyCmp (gs l) φ) (hP : BaseChangeCertified)
    (hC : ∀ k : ℕ, 2 ≤ k → k < 12 → lowCoreP St k)
    (hker : ∀ l ∈ Set.Ioo 23.4639607 23.4639762, (z l).re = 0 → ∀ k : ℕ, 2 ≤ k → k < 12 →
      ∀ v, Shifted l (u l) (k * z l) v 0 → ∃ x, UKz z gs k l x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0)) :
    ∀ l ∈ Set.Ioo 23.4639607 23.4639762, (z l).re = 0 →
      |LC / l * (z l).im - 8.5561| < 0.00251 →
      ∀ k : ℕ, 2 ≤ k → k < 12 →
      let zz := z l
      let L := UKz z gs k l
      ∃ (n : ℕ) (B : HSK k →L[ℂ] HSK k) (Λ : HSK k →L[ℂ] EuclideanSpace ℂ (Fin n))
        (P : HSK k →L[ℂ] St) (g m : HSK k → ℝ) (d : ℂ) (r ω : ℝ),
        0.1868 * k ≤ r ∧ |(k : ℝ) * 8.5561 - ω| ≤ 0.000001 * k ∧
        (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / r) ∧
        (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta k : ℂ) * Complex.I ∧
        (∀ w, ∃ z' : ℂ, ‖z'‖ ≤ LC*0.0000002*64.75 * ‖w‖^2 ∧
          ((5404319552844595/18014398509481984:ℝ)-rotGamma k)*‖w‖^2 ≤
            (d * (inner ℂ w (L w) + z')).re + ‖Λ w‖^2) ∧
        (∀ x y, ‖inner ℂ y ((L - B) x)‖ ≤
          |l - LC| / l * g x * g y + LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ +
          (0.32 * |l - LC| + LC * 0.000002) * m x * g y +
            |(k : ℝ) * (LC / l * zz.im) - ω| * m x * m y) ∧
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
              ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)) ∧
        (∀ v, Shifted l (u l) (k * zz) v 0 → ∃ x, L x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0)) := by
  intro l hl hz hν k hk2 hk
  obtain ⟨φ, hφ⟩ := hs l hl
  obtain ⟨n, B, Λ, P, g, m, d, r, ω, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    low_of_coreP (St := St) z gs hl hz hν hφ hP hk2 hk (hC k hk2 hk)
  exact ⟨n, B, Λ, P, g, m, d, r, ω, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hker l hl hz k hk2 hk⟩

end Freq
end Karman.Wake

#print axioms Karman.Wake.Freq.low_compareP
#print axioms Karman.Wake.Freq.low_of_coreP
#print axioms Karman.Wake.Freq.low_dischargeP
