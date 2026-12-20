import Karman.ConvCart

/-! # `ConvDiffInt`: differentiation in λ under the integral, unconditionally

`notes/lean/convcart-done.md`, "Summary of what is left", item 4.

* `field_lam`: there are ε > 0, finite seam sets K₁, K₂ and C such that for every q of the open half strip off
  the seams, every m ∈ {2, …, 6} and every real l with |l − λ_c| < ε, the base field l ↦ `baseFieldAt l m q`
  is differentiable at l, its derivative is bounded by C when q.1 ≤ ξL, and it equals a measurable
  representative built from the complex continuation (`dirC`, `lap2` of `BaseLocLam`).
  Source: `tameH_matched` (first derivatives, holomorphic in λ on |z − λ_c| < λ_c/2) and `LapHolo`
  (second derivatives, from `tameH2_exterior`), with the Cauchy estimate `cauchy_half`.
* `flatPair_split`: the order-o convection integrand is Σ_{m=2}^{6} P_{5o+m}(fold x) · E_m(x), with E_m the
  integrand of the unit field in slot m (l-independent).
* `integrable_flatPair`: the pairing integrand of a square-integrable flat triple is integrable.
* **`convDiffInt : ConvDiffInt A`** for every archive A, by
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with the bound C Σ_m ‖E_m‖.
-/

noncomputable section
namespace Karman.Wake
namespace Stress
open MeasureTheory Set Filter Real Karman.Wake.BaseBound Metric
open scoped Topology ComplexConjugate

/-! ## The λ-derivative of the base fields, pointwise with a uniform bound -/

/-- The measurable representative of `baseFieldAt l m q` off the seams. -/
def fieldRep (m : ℕ) (l : ℝ) (q : ℝ × ℝ) : ℝ :=
  if m = 4 then Real.exp (-2 * q.1) * (lap2 (l : ℂ) q).re
  else Bk m q.1 * (Ak m q.1 q.2 + (dirC (vk m) (l : ℂ) q).re)

/-- Derivative of `a (b + Re f(s))` at a real point of a disc where f is holomorphic. -/
lemma hasDerivAt_affine_re {f : ℂ → ℂ} {c : ℂ} {r : ℝ} {g : ℝ → ℝ} {a b l : ℝ}
    (hf : DifferentiableOn ℂ f (ball c r)) (hl : (l : ℂ) ∈ ball c r)
    (he : g =ᶠ[𝓝 l] fun s => a * (b + (f s).re)) :
    HasDerivAt g (a * (deriv f l).re) l := by
  have hd : HasDerivAt f (deriv f l) l :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hl)).hasDerivAt
  exact ((hd.real_of_complex.const_add b).const_mul a).congr_of_eventuallyEq he

lemma mem_ball_LC_of {ε R : ℝ} (hεR : ε ≤ R / 2) {l : ℝ} (hl : l ∈ ball LC ε) :
    (l : ℂ) ∈ ball (LC : ℂ) (R / 2) :=
  Karman.Wake.ofReal_mem_ball (ball_subset_ball hεR hl)

lemma eventually_ball_real {ε R : ℝ} (hRL : R ≤ LC) (hεR : ε ≤ R / 2) (hR : 0 < R) {l : ℝ}
    (hl : l ∈ ball LC ε) : ∀ᶠ s : ℝ in 𝓝 l, (s : ℂ) ∈ ball (LC : ℂ) R ∧ 0 ≤ s := by
  have hlR : l ∈ ball LC R := ball_subset_ball (by linarith) hl
  filter_upwards [isOpen_ball.mem_nhds hlR] with s hs
  refine ⟨Karman.Wake.ofReal_mem_ball hs, ?_⟩
  rw [mem_ball, Real.dist_eq] at hs
  linarith [(abs_lt.1 hs).1]

lemma baseFieldAt_four (l ξ θ : ℝ) : baseFieldAt l 4 ξ θ = Real.exp (-2 * ξ) * baseLap l ξ θ := by
  simp [baseFieldAt]

/-- The first-order fields m ∈ {2, 3, 5, 6}: derivative in λ, Cauchy bound, representative. -/
lemma field_first {k : ℕ} (hk : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6) {R C0 ε : ℝ} (hR : 0 < R)
    (hRL : R ≤ LC) (hεR : ε ≤ R / 2) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hT : DifferentiableOn ℂ (fun z => Karman.BaseC.matchedC z q.1 q.2) (ball (LC : ℂ) R) ∧
      (∀ v, DifferentiableOn ℂ
        (fun z => fderiv ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC z q.1 q.2) q v) (ball (LC : ℂ) R)) ∧
      ∀ z ∈ ball (LC : ℂ) R, DifferentiableAt ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC z q.1 q.2) q ∧
        ‖Karman.BaseC.matchedC z q.1 q.2‖ ≤ C0 * Real.exp (1 * q.1) ∧
        ‖fderiv ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC z q.1 q.2) q‖ ≤ C0 * Real.exp (1 * q.1))
    {l : ℝ} (hl : l ∈ ball LC ε) :
    HasDerivAt (fun l' => baseFieldAt l' k q.1 q.2)
        (Bk k q.1 * (deriv (fun z => dirC (vk k) z q) (l : ℂ)).re) l ∧
      |Bk k q.1 * (deriv (fun z => dirC (vk k) z q) (l : ℂ)).re| ≤ C0 / (R / 2) ∧
      baseFieldAt l k q.1 q.2 = fieldRep k l q := by
  obtain ⟨-, g, bd⟩ := hT
  have he : (fun l' => baseFieldAt l' k q.1 q.2) =ᶠ[𝓝 l]
      fun s => Bk k q.1 * (Ak k q.1 q.2 + (dirC (vk k) (s : ℂ) q).re) := by
    filter_upwards [eventually_ball_real hRL hεR hR hl] with s hs
    exact baseFieldAt_rep hk hs.2 hq (bd _ hs.1).1
  have hl2 : (l : ℂ) ∈ ball (LC : ℂ) (R / 2) := mem_ball_LC_of hεR hl
  have hlb : (l : ℂ) ∈ ball (LC : ℂ) R := ball_subset_ball (by linarith) hl2
  have hl0 : 0 ≤ l := (eventually_ball_real hRL hεR hR hl).self_of_nhds.2
  refine ⟨hasDerivAt_affine_re (g (vk k)) hlb he, ?_, ?_⟩
  · have hM : ∀ z ∈ ball (LC : ℂ) R, ‖dirC (vk k) z q‖ ≤ C0 * Real.exp q.1 := fun z hz => by
      have hb := (bd z hz).2.2
      rw [one_mul] at hb
      refine ((fderiv ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC z q.1 q.2) q).le_opNorm _).trans ?_
      rw [norm_vk, mul_one]
      exact hb
    have hc : ‖deriv (fun z => dirC (vk k) z q) (l : ℂ)‖ ≤ C0 * Real.exp q.1 / (R / 2) :=
      Karman.Wake.cauchy_half hR (g (vk k)) hM hl2
    have hre : |(deriv (fun z => dirC (vk k) z q) (l : ℂ)).re| ≤ C0 * Real.exp q.1 / (R / 2) :=
      (Complex.abs_re_le_norm _).trans hc
    have hB := Bk_le k hq.1.le
    have hB0 := Bk_pos k q.1
    have hX : (0 : ℝ) < R / 2 := half_pos hR
    have hRne : R ≠ 0 := hR.ne'
    have he' : Real.exp (-q.1) * (C0 * Real.exp q.1 / (R / 2)) = C0 / (R / 2) := by
      rw [Real.exp_neg]; field_simp
    rw [abs_mul, abs_of_pos hB0, ← he']
    exact mul_le_mul hB hre (abs_nonneg _) (Real.exp_pos _).le
  · have h4 : k ≠ 4 := by omega
    rw [fieldRep, if_neg h4]
    exact baseFieldAt_rep hk hl0 hq (bd _ hlb).1

/-- The second-order field m = 4: derivative in λ, Cauchy bound for ξ ≤ ξL, representative. -/
lemma field_lap {R R₁ M ε : ℝ} (hR : 0 < R) (hRL : R ≤ LC) (hR₁ : 0 < R₁) (hR₁R : R₁ ≤ R)
    (hεR₁ : ε ≤ R₁ / 2) {Kξ Kθ : Finset ℝ} {q : ℝ × ℝ} (hq : q ∈ strip) (h1 : q.1 ∉ Kξ)
    (h2 : q.2 ∉ Kθ)
    (hD : ∀ z ∈ ball (LC : ℂ) R, ∀ p ∈ strip, p.1 ∉ Kξ → p.2 ∉ Kθ →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC z q.1 q.2) p)
    (hL : (∀ z ∈ ball (LC : ℂ) R₁, DifferentiableAt ℝ (fun s => dirC ((1 : ℝ), (0 : ℝ)) z (s, q.2)) q.1 ∧
        DifferentiableAt ℝ (fun t => dirC ((0 : ℝ), (1 : ℝ)) z (q.1, t)) q.2) ∧
      DifferentiableOn ℂ (fun z => lap2 z q) (ball (LC : ℂ) R₁) ∧
      (q.1 ≤ TrialStream.ξL → ∀ z ∈ ball (LC : ℂ) R₁, ‖lap2 z q‖ ≤ M))
    {l : ℝ} (hl : l ∈ ball LC ε) :
    HasDerivAt (fun l' => baseFieldAt l' 4 q.1 q.2)
        (Real.exp (-2 * q.1) * (deriv (fun z => lap2 z q) (l : ℂ)).re) l ∧
      (q.1 ≤ TrialStream.ξL →
        |Real.exp (-2 * q.1) * (deriv (fun z => lap2 z q) (l : ℂ)).re| ≤ M / (R₁ / 2)) ∧
      baseFieldAt l 4 q.1 q.2 = fieldRep 4 l q := by
  have hR₁L : R₁ ≤ LC := hR₁R.trans hRL
  have rep : ∀ s : ℝ, (s : ℂ) ∈ ball (LC : ℂ) R₁ → 0 ≤ s →
      baseFieldAt s 4 q.1 q.2 = Real.exp (-2 * q.1) * (0 + (lap2 (s : ℂ) q).re) := fun s hs hs0 => by
    have hsR : (s : ℂ) ∈ ball (LC : ℂ) R := ball_subset_ball hR₁R hs
    rw [baseFieldAt_four, zero_add,
      baseLap_rep hs0 hq h1 h2 (fun p hp hp1 hp2 => hD _ hsR p hp hp1 hp2) (hL.1 _ hs).1 (hL.1 _ hs).2]
  have hev := eventually_ball_real hR₁L hεR₁ hR₁ hl
  have he : (fun l' => baseFieldAt l' 4 q.1 q.2) =ᶠ[𝓝 l]
      fun s => Real.exp (-2 * q.1) * (0 + (lap2 (s : ℂ) q).re) := by
    filter_upwards [hev] with s hs
    exact rep s hs.1 hs.2
  have hl2 : (l : ℂ) ∈ ball (LC : ℂ) (R₁ / 2) := mem_ball_LC_of hεR₁ hl
  have hlb : (l : ℂ) ∈ ball (LC : ℂ) R₁ := ball_subset_ball (by linarith) hl2
  refine ⟨hasDerivAt_affine_re hL.2.1 hlb he, fun hξ => ?_, ?_⟩
  · have hc : ‖deriv (fun z => lap2 z q) (l : ℂ)‖ ≤ M / (R₁ / 2) :=
      Karman.Wake.cauchy_half hR₁ hL.2.1 (hL.2.2 hξ) hl2
    have hre := (Complex.abs_re_le_norm (deriv (fun z => lap2 z q) (l : ℂ))).trans hc
    have hE : Real.exp (-2 * q.1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hq.1])
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-2 * q.1) * |(deriv (fun z => lap2 z q) (l : ℂ)).re|
        ≤ 1 * |(deriv (fun z => lap2 z q) (l : ℂ)).re| :=
          mul_le_mul_of_nonneg_right hE (abs_nonneg _)
      _ ≤ M / (R₁ / 2) := by rw [one_mul]; exact hre
  · rw [rep l hlb hev.self_of_nhds.2, fieldRep, if_pos rfl, zero_add]

/-- `LapHolo` holds (Round 13 chain). -/
lemma lapHolo : LapHolo :=
  lapHolo_of_ext (lapHoloExt_of_tameH2 (half_pos lc_pos)
    (tameH2_extC (tameH2_exterior (half_pos lc_pos) (half_lt_self lc_pos))))

/-- **The base fields m = 2, …, 6 are differentiable in λ near λ_c, off z-free seams, with a uniform bound
for ξ ≤ ξL and a measurable representative.** -/
theorem field_lam : ∃ ε > 0, ∃ K1 K2 : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ strip, q.1 ∉ K1 → q.2 ∉ K2 →
    (∀ l ∈ ball LC ε, DifferentiableAt ℝ (fun s => dirC ((1 : ℝ), (0 : ℝ)) (l : ℂ) (s, q.2)) q.1 ∧
      DifferentiableAt ℝ (fun t => dirC ((0 : ℝ), (1 : ℝ)) (l : ℂ) (q.1, t)) q.2) ∧
    ∀ m : ℕ, 2 ≤ m → m ≤ 6 → ∀ l ∈ ball LC ε,
      HasDerivAt (fun l' => baseFieldAt l' m q.1 q.2) (deriv (fun l' => baseFieldAt l' m q.1 q.2) l) l ∧
      (q.1 ≤ TrialStream.ξL → |deriv (fun l' => baseFieldAt l' m q.1 q.2) l| ≤ C) ∧
      baseFieldAt l m q.1 q.2 = fieldRep m l q := by
  set R : ℝ := LC / 2 with hRdef
  have hR : 0 < R := half_pos lc_pos
  have hRL : R ≤ LC := (half_lt_self lc_pos).le
  obtain ⟨Kξ, Kθ, C0, -, hT⟩ := Karman.BaseC.tameH_matched hR (half_lt_self lc_pos)
  obtain ⟨R₀, hR₀, L1, L2, M, hLH⟩ := lapHolo
  set R₁ : ℝ := min R₀ R with hR₁def
  have hR₁ : 0 < R₁ := lt_min hR₀ hR
  have hR₁R : R₁ ≤ R := min_le_right _ _
  have hR₁0 : R₁ ≤ R₀ := min_le_left _ _
  set ε : ℝ := R₁ / 2 with hεdef
  have hε : 0 < ε := half_pos hR₁
  have hεR : ε ≤ R / 2 := by linarith
  set C : ℝ := max (max (C0 / (R / 2)) (M / (R₁ / 2))) 0 with hCdef
  refine ⟨ε, hε, Kξ ∪ L1, Kθ ∪ L2, C, le_max_right _ _, fun q hq h1 h2 => ?_⟩
  have h1a : q.1 ∉ Kξ := fun h => h1 (Finset.mem_union_left _ h)
  have h1b : q.1 ∉ L1 := fun h => h1 (Finset.mem_union_right _ h)
  have h2a : q.2 ∉ Kθ := fun h => h2 (Finset.mem_union_left _ h)
  have h2b : q.2 ∉ L2 := fun h => h2 (Finset.mem_union_right _ h)
  obtain ⟨hLd, hLh, hLb⟩ := hLH q hq h1b h2b
  have hL : (∀ z ∈ ball (LC : ℂ) R₁, DifferentiableAt ℝ (fun s => dirC ((1 : ℝ), (0 : ℝ)) z (s, q.2)) q.1 ∧
        DifferentiableAt ℝ (fun t => dirC ((0 : ℝ), (1 : ℝ)) z (q.1, t)) q.2) ∧
      DifferentiableOn ℂ (fun z => lap2 z q) (ball (LC : ℂ) R₁) ∧
      (q.1 ≤ TrialStream.ξL → ∀ z ∈ ball (LC : ℂ) R₁, ‖lap2 z q‖ ≤ M) :=
    ⟨fun z hz => hLd z (ball_subset_ball hR₁0 hz), hLh.mono (ball_subset_ball hR₁0),
      fun hξ z hz => hLb hξ z (ball_subset_ball hR₁0 hz)⟩
  have hD : ∀ z ∈ ball (LC : ℂ) R, ∀ p ∈ strip, p.1 ∉ Kξ → p.2 ∉ Kθ →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => Karman.BaseC.matchedC z q.1 q.2) p := fun z hz p hp hp1 hp2 =>
    ((hT p hp hp1 hp2).2.2 z hz).1
  refine ⟨fun l hl => hL.1 _ (Karman.Wake.ofReal_mem_ball (ball_subset_ball (by linarith) hl)),
    fun m hm2 hm6 l hl => ?_⟩
  by_cases hm4 : m = 4
  · subst hm4
    obtain ⟨hd, hb, hr⟩ := field_lap hR hRL hR₁ hR₁R (le_refl _) hq h1a h2a hD hL hl
    refine ⟨hd.differentiableAt.hasDerivAt, fun hξ => ?_, hr⟩
    rw [hd.deriv]
    exact (hb hξ).trans ((le_max_right _ _).trans (le_max_left _ _))
  · have hk : m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 6 := by omega
    obtain ⟨hd, hb, hr⟩ := field_first hk hR hRL hεR hq (hT q hq h1a h2a) hl
    refine ⟨hd.differentiableAt.hasDerivAt, fun _ => ?_, hr⟩
    rw [hd.deriv]
    exact hb.trans ((le_max_left _ _).trans (le_max_left _ _))

/-! ## The integrand as a combination of unit-field integrands -/

/-- The unit field in slot m: `P m' = 1` if m' = m, else 0. -/
def unitField (m : ℕ) : ℕ → ℝ → ℝ → ℂ := fun m' _ _ => if m' = m then 1 else 0

lemma loc_unitField (m m' : ℕ) : Loc (unitField m m') := by
  refine Loc.of_pt measurable_const 1 fun ξ θ _ _ _ => ?_
  unfold unitField; split_ifs <;> simp

/-- **Linearity in the base fields.** -/
lemma flatPair_split (P : ℕ → ℝ → ℝ → ℂ) (adj : Bool) (o : ℕ) (L Dx Dt : ℝ → ℝ → ℂ) (u : Field ℂ)
    (x : Point) :
    flatPair (convP P adj o L Dx Dt) u x =
      ∑ i : Fin 5, atHalf (P (5 * o + ((i : ℕ) + 2))) (lp x) *
        flatPair (convP (unitField ((i : ℕ) + 2)) adj 0 L Dx Dt) u x := by
  rw [Fin.sum_univ_five]
  cases adj <;>
  simp [flatPair, curlFn, velFn, atHalf, convP, convOf, unitField] <;> ring

/-- The pairing integrand of a square-integrable flat triple with a trial field is integrable. -/
lemma integrable_flatPair {F : Flat} (hF : FL2 F) (w : VK.TestSol κ₁) :
    Integrable (flatPair F w.val) dx := by
  have hi := (L2.integrable_inner (𝕜 := ℂ) (VK.curlMap κ₁ (VK.toVκ κ₁ w)) (hF.1.toLp (curlFn F))).add
    (L2.integrable_inner (𝕜 := ℂ) (((Real.sqrt κ₁ : ℝ) : ℂ) • VK.ι₀ₗ κ₁ w) (hF.2.toLp (velFn F)))
  refine hi.congr ?_
  filter_upwards [curlMap_toVκ_ae w, MemLp.coeFn_toLp hF.1, MemLp.coeFn_toLp hF.2,
    Lp.coeFn_smul ((Real.sqrt κ₁ : ℝ) : ℂ) (VK.ι₀ₗ κ₁ w), VK.coeFn_ι₀ₗ κ₁ w] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply]
  rw [h1, h2, h3, h4, Pi.smul_apply, h5, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [flatPair, RCLike.inner_apply', VK.vec_apply]
  rw [show ((Real.sqrt κ₁ : ℝ) : ℂ) = sk from rfl, conj_sk]

/-- A flat triple that vanishes for ξ > ξL gives a zero integrand there. -/
lemma flatPair_far {F : Flat} (hF : ∀ slot ξ θ, TrialStream.ξL < ξ → F slot ξ θ = 0) (u : Field ℂ)
    {x : Point} (hx : TrialStream.ξL < (lp x).re) : flatPair F u x = 0 := by
  have h : ∀ slot θ, F slot (lp x).re θ = 0 := fun slot θ => hF slot _ θ hx
  simp [flatPair, curlFn, velFn, atHalf, h]

/-! ## Differentiation under the integral -/

/-- **`ConvDiffInt A` holds for every archive A** (no hypothesis). -/
theorem convDiffInt (A : TrialData.TrialArchive) : ConvDiffInt A := by
  intro k n w
  obtain ⟨ε, hε, K1, K2, C, hC, hfl⟩ := field_lam
  set adj : Bool := decide (k = 1) with hadj
  have hgood : ∀ m, GoodF (convP (unitField m) adj 0 (trialLap A k n) (trialDx A k n) (trialDt A k n)) :=
    fun m => goodF_convP adj (fun m' _ => loc_unitField m m') 0 (by norm_num) (good_trialLap A k n)
      (good_trialDx A k n) (good_trialDt A k n)
  set E : ℕ → Point → ℂ := fun m x =>
    flatPair (convP (unitField m) adj 0 (trialLap A k n) (trialDx A k n) (trialDt A k n)) w.val x with hE
  set G : ℝ → ℕ → Point → ℝ := fun l m x => baseFieldAt l m (fold x).1 (fold x).2 with hG
  set F : ℝ → Point → ℂ := fun l x =>
    flatPair (convP (fieldAt l) adj 0 (trialLap A k n) (trialDx A k n) (trialDt A k n)) w.val x with hF
  set F' : ℝ → Point → ℂ := fun l x =>
    ∑ i : Fin 5, ((deriv (fun l' => G l' ((i : ℕ) + 2) x) l : ℝ) : ℂ) * E ((i : ℕ) + 2) x with hF'
  set O : Point → ℂ := fun x =>
    flatPair (convP progField adj 1 (trialLap A k n) (trialDx A k n) (trialDt A k n)) w.val x with hO
  -- linearity
  have hsplit : ∀ l x, F l x = ∑ i : Fin 5, ((G l ((i : ℕ) + 2) x : ℝ) : ℂ) * E ((i : ℕ) + 2) x := by
    intro l x
    simp only [hF, hE, hG]
    rw [flatPair_split]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have h0 : (i : ℕ) + 2 ≠ 0 := by omega
    have h1 : (i : ℕ) + 2 ≠ 1 := by omega
    have h6 : (i : ℕ) + 2 ≤ 6 := by omega
    rw [show 5 * 0 + ((i : ℕ) + 2) = (i : ℕ) + 2 by ring]
    simp [atHalf, fieldAt, h1, h6, fold]
  have hO1 : ∀ x, O x = ∑ i : Fin 5,
      ((H0 * deriv (fun l' => G l' ((i : ℕ) + 2) x) LC : ℝ) : ℂ) * E ((i : ℕ) + 2) x := by
    intro x
    simp only [hO, hE, hG]
    rw [flatPair_split]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [atHalf]
    rw [progField_lam (m := 5 * 1 + ((i : ℕ) + 2)) (by omega),
      show 5 * 1 + ((i : ℕ) + 2) - 5 = (i : ℕ) + 2 by omega]
    rfl
  have hEint : ∀ m, Integrable (E m) dx := fun m => integrable_flatPair (hgood m).fl2 w
  have hEfar : ∀ m x, TrialStream.ξL < (lp x).re → E m x = 0 := fun m x hx =>
    flatPair_far (fun slot ξ θ h => (hgood m slot).far ξ θ h) w.val hx
  -- the good set
  have haeS : ∀ᵐ p ∂(volume.restrict stripS), p ∈ strip ∧ p.1 ∉ K1 ∧ p.2 ∉ K2 := by
    rw [restrict_stripS]
    filter_upwards [ae_restrict_mem isOpen_strip.measurableSet,
      ae_restrict_of_ae (ae_off_seams K1 K2)] with p h1 h2
    exact ⟨h1, h2⟩
  have hae : ∀ᵐ x ∂dx, fold x ∈ strip ∧ (fold x).1 ∉ K1 ∧ (fold x).2 ∉ K2 := qmp_fold.ae haeS
  -- measurability of the fields at l near λ_c
  have hGm : ∀ l ∈ ball LC ε, ∀ m, 2 ≤ m → m ≤ 6 → AEStronglyMeasurable (fun x => G l m x) dx := by
    intro l hl m hm2 hm6
    have hdir : ∀ v, Measurable (dirC v (l : ℂ)) := fun v => by
      unfold dirC; exact measurable_fderiv_apply_const ℝ _ _
    have hrep : AEStronglyMeasurable (fun p : ℝ × ℝ => fieldRep m l p) (volume.restrict stripS) := by
      unfold fieldRep
      split_ifs with h4
      · have hd1 : ∀ᵐ p ∂(volume.restrict stripS),
            DifferentiableAt ℝ (fun s => dirC ((1 : ℝ), (0 : ℝ)) (l : ℂ) (s, p.2)) p.1 :=
          haeS.mono fun p hp => ((hfl p hp.1 hp.2.1 hp.2.2).1 l hl).1
        have hd2 : ∀ᵐ p ∂(volume.restrict stripS),
            DifferentiableAt ℝ (fun t => dirC ((0 : ℝ), (1 : ℝ)) (l : ℂ) (p.1, t)) p.2 :=
          haeS.mono fun p hp => ((hfl p hp.1 hp.2.1 hp.2.2).1 l hl).2
        have hlap : AEStronglyMeasurable (fun p => lap2 (l : ℂ) p) (volume.restrict stripS) :=
          (aesm_deriv_fst (hdir _) hd1).add (aesm_deriv_snd (hdir _) hd2)
        have hc : Continuous fun p : ℝ × ℝ => Real.exp (-2 * p.1) := by fun_prop
        exact hc.aestronglyMeasurable.mul (Complex.continuous_re.comp_aestronglyMeasurable hlap)
      · have hA : Measurable (fun p : ℝ × ℝ => Ak m p.1 p.2) := by
          unfold Ak; split_ifs <;> fun_prop
        exact (continuous_Bk m).aestronglyMeasurable.mul (hA.aestronglyMeasurable.add
          (Complex.continuous_re.comp_aestronglyMeasurable (hdir _).aestronglyMeasurable))
    have hS : AEStronglyMeasurable (fun p : ℝ × ℝ => baseFieldAt l m p.1 p.2) (volume.restrict stripS) :=
      hrep.congr (haeS.mono fun p hp => (((hfl p hp.1 hp.2.1 hp.2.2).2 m hm2 hm6 l hl).2.2).symm)
    exact hS.comp_quasiMeasurePreserving qmp_fold
  have hF_meas : ∀ᶠ l in 𝓝 LC, AEStronglyMeasurable (F l) dx := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with l hl
    have e : F l = fun x => ∑ i : Fin 5, ((G l ((i : ℕ) + 2) x : ℝ) : ℂ) * E ((i : ℕ) + 2) x :=
      funext (hsplit l)
    rw [e]
    exact Finset.aestronglyMeasurable_fun_sum _ fun (i : Fin 5) _ =>
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hGm l hl ((i : ℕ) + 2) (by omega) (by have := i.isLt; omega))).mul (hEint _).aestronglyMeasurable
  have hF_int : Integrable (F LC) dx := by
    have e : F LC = fun x =>
        flatPair (convP progField adj 0 (trialLap A k n) (trialDx A k n) (trialDt A k n)) w.val x := by
      simp only [hF]; rw [convP_fieldAt_LC]
    rw [e]
    exact integrable_flatPair (fl2_conv A k n 0) w
  have hF'eq : F' LC = fun x => (H0 : ℂ)⁻¹ * O x := by
    funext x
    rw [hO1 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hH := H0C_ne_zero
    rw [Complex.ofReal_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hH, one_mul]
  have hOint : Integrable O dx := integrable_flatPair (fl2_conv A k n 1) w
  have hF'_meas : AEStronglyMeasurable (F' LC) dx := by
    rw [hF'eq]; exact (hOint.const_mul _).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂dx, ∀ l ∈ ball LC ε, ‖F' l x‖ ≤ ∑ i : Fin 5, C * ‖E ((i : ℕ) + 2) x‖ := by
    filter_upwards [hae] with x hx l hl
    obtain ⟨hq, h1, h2⟩ := hx
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hξ : (fold x).1 ≤ TrialStream.ξL
    · exact mul_le_mul_of_nonneg_right
        (((hfl _ hq h1 h2).2 ((i : ℕ) + 2) (by omega) (by have := i.isLt; omega) l hl).2.1 hξ) (norm_nonneg _)
    · rw [hEfar _ x (not_le.1 hξ), norm_zero, mul_zero, mul_zero]
  have hbound_int : Integrable (fun x => ∑ i : Fin 5, C * ‖E ((i : ℕ) + 2) x‖) dx :=
    integrable_finsetSum _ fun i _ => (hEint _).norm.const_mul C
  have h_diff : ∀ᵐ x ∂dx, ∀ l ∈ ball LC ε, HasDerivAt (F · x) (F' l x) l := by
    filter_upwards [hae] with x hx l hl
    obtain ⟨hq, h1, h2⟩ := hx
    have e : (F · x) = fun l => ∑ i : Fin 5, ((G l ((i : ℕ) + 2) x : ℝ) : ℂ) * E ((i : ℕ) + 2) x :=
      funext fun l => hsplit l x
    rw [e]
    exact HasDerivAt.fun_sum fun (i : Fin 5) _ =>
      (((hfl _ hq h1 h2).2 ((i : ℕ) + 2) (by omega) (by have := i.isLt; omega) l hl).1.ofReal_comp).mul_const _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := dx) (F := F) (x₀ := LC)
    (isOpen_ball.mem_nhds (mem_ball_self hε)) hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hint : ∫ x, F' LC x ∂dx = (H0 : ℂ)⁻¹ * convLHS A progField k n 1 w := by
    rw [hF'eq, integral_const_mul, show (∫ x, O x ∂dx) = convLHS A progField k n 1 w from rfl]
  rw [← hint]
  exact key.2

end Stress
end Karman.Wake

#print axioms Karman.Wake.Stress.field_lam
#print axioms Karman.Wake.Stress.flatPair_split
#print axioms Karman.Wake.Stress.integrable_flatPair
#print axioms Karman.Wake.Stress.convDiffInt
