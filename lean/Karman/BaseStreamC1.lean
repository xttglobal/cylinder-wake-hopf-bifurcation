import Karman.MatchedAxis
import Karman.Statement
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The Cartesian base stream is C¹ on ℝ², with zero gradient on the closed disc

`notes/lean/basestream-c1-done.md`. Given the knot data (`RadialKnotsData`, `AngularKnotsData`, `WallKnotData`,
`AxisKnotData`; BLOCKED data facts checked exactly by `notes/lean/knots_check.py`):

* `baseStream_contDiff`: `ContDiff ℝ 1 (baseStream l)`.
* `baseStream_fderiv_disc`: `fderiv ℝ (baseStream l) x = 0` when `radius x ≤ 1`.

Route. Let p = `matched l` and z = x₁ + i x₂. Globally, `baseStream l x = H₁ (log r, arg z)`, where
H₁(ξ, θ) = 0 for ξ ≤ 0 and e^ξ sin θ + q₁(ξ, θ) for ξ > 0, q₁ the odd extension of p across θ = 0. On x₁ < 0,
`baseStream l x = H₂ (log r, arg (−z))` with H₂ built the same way from q₂(ξ, φ), the odd extension of
−p(ξ, π − φ) across φ = 0. Both odd extensions are C¹ because p vanishes on θ = 0 and θ = π (the glue lemma
`glue_hasFDerivAt` across a hyperplane); both H's are C¹ because the wall values and wall derivative of p make
e^ξ sin θ + q vanish with its derivative on ξ = 0. (log r, arg z) is smooth where z is off the cut (−∞, 0].
-/

noncomputable section
namespace Karman.Wake.BaseStream
open Real Filter Set
open scoped Topology

/-! ## Gluing two C¹ functions across a hyperplane -/

section Glue
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma glue_hasFDerivAt (ℓ : E →L[ℝ] ℝ) {f₁ f₂ : E → ℝ} (h₁ : Differentiable ℝ f₁)
    (h₂ : Differentiable ℝ f₂) (h0 : ∀ x, ℓ x = 0 → f₁ x = f₂ x)
    (hd : ∀ x, ℓ x = 0 → fderiv ℝ f₁ x = fderiv ℝ f₂ x) (x : E) :
    HasFDerivAt (fun y => if ℓ y ≤ 0 then f₁ y else f₂ y)
      (if ℓ x ≤ 0 then fderiv ℝ f₁ x else fderiv ℝ f₂ x) x := by
  have hA : ∀ z, ℓ z ≤ 0 → (if ℓ z ≤ 0 then f₁ z else f₂ z) = f₁ z := fun z hz => if_pos hz
  have hB : ∀ z, 0 ≤ ℓ z → (if ℓ z ≤ 0 then f₁ z else f₂ z) = f₂ z := fun z hz => by
    split_ifs with h
    · exact h0 z (le_antisymm h hz)
    · rfl
  have A : ℓ x ≤ 0 → HasFDerivWithinAt (fun y => if ℓ y ≤ 0 then f₁ y else f₂ y) (fderiv ℝ f₁ x)
      {z | ℓ z ≤ 0} x := fun hx =>
    (h₁ x).hasFDerivAt.hasFDerivWithinAt.congr (fun z hz => hA z hz) (hA x hx)
  have B : 0 ≤ ℓ x → HasFDerivWithinAt (fun y => if ℓ y ≤ 0 then f₁ y else f₂ y) (fderiv ℝ f₂ x)
      {z | 0 ≤ ℓ z} x := fun hx =>
    (h₂ x).hasFDerivAt.hasFDerivWithinAt.congr (fun z hz => hB z hz) (hB x hx)
  rcases lt_trichotomy (ℓ x) 0 with h | h | h
  · rw [if_pos h.le]
    refine (A h.le).hasFDerivAt ?_
    exact Filter.mem_of_superset
      ((isOpen_lt ℓ.continuous continuous_const).mem_nhds (show ℓ x < 0 from h))
      (fun z hz => le_of_lt (show ℓ z < 0 from hz))
  · rw [if_pos h.le]
    have hu := (A h.le).union ((hd x h) ▸ B h.ge)
    have e : {z | ℓ z ≤ 0} ∪ {z | 0 ≤ ℓ z} = (univ : Set E) := by
      ext z
      simp only [mem_union, mem_setOf_eq, mem_univ, iff_true]
      exact le_total _ _
    rwa [e, hasFDerivWithinAt_univ] at hu
  · rw [if_neg (not_le.2 h)]
    refine (B h.le).hasFDerivAt ?_
    exact Filter.mem_of_superset
      ((isOpen_lt continuous_const ℓ.continuous).mem_nhds (show 0 < ℓ x from h))
      (fun z hz => le_of_lt (show 0 < ℓ z from hz))

lemma glue_contDiff (ℓ : E →L[ℝ] ℝ) {f₁ f₂ : E → ℝ} (h₁ : ContDiff ℝ 1 f₁)
    (h₂ : ContDiff ℝ 1 f₂) (h0 : ∀ x, ℓ x = 0 → f₁ x = f₂ x)
    (hd : ∀ x, ℓ x = 0 → fderiv ℝ f₁ x = fderiv ℝ f₂ x) :
    ContDiff ℝ 1 (fun y => if ℓ y ≤ 0 then f₁ y else f₂ y) := by
  have H := glue_hasFDerivAt ℓ (h₁.differentiable one_ne_zero) (h₂.differentiable one_ne_zero) h0 hd
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (H x).differentiableAt, ?_⟩
  have e : fderiv ℝ (fun y => if ℓ y ≤ 0 then f₁ y else f₂ y) =
      fun x => if ℓ x ≤ 0 then fderiv ℝ f₁ x else fderiv ℝ f₂ x := funext fun x => (H x).fderiv
  rw [e]
  exact Continuous.if_le (h₁.continuous_fderiv one_ne_zero) (h₂.continuous_fderiv one_ne_zero)
    ℓ.continuous continuous_const hd

end Glue

/-! ## Partial derivatives in the plane -/

lemma clm_ext {L M : ℝ × ℝ →L[ℝ] ℝ} (h1 : L (1, 0) = M (1, 0)) (h2 : L (0, 1) = M (0, 1)) : L = M := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

lemma fderiv_apply_fst {K : ℝ × ℝ → ℝ} {a b d : ℝ} (hK : DifferentiableAt ℝ K (a, b))
    (h : HasDerivAt (fun t => K (t, b)) d a) : fderiv ℝ K (a, b) (1, 0) = d := by
  have hc : HasDerivAt (fun t : ℝ => (t, b)) ((1 : ℝ), (0 : ℝ)) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  exact (HasFDerivAt.comp_hasDerivAt a hK.hasFDerivAt hc).unique h

lemma fderiv_apply_snd {K : ℝ × ℝ → ℝ} {a b d : ℝ} (hK : DifferentiableAt ℝ K (a, b))
    (h : HasDerivAt (fun t => K (a, t)) d b) : fderiv ℝ K (a, b) (0, 1) = d := by
  have hc : HasDerivAt (fun t : ℝ => (a, t)) ((0 : ℝ), (1 : ℝ)) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  exact (HasFDerivAt.comp_hasDerivAt b hK.hasFDerivAt hc).unique h

/-! ## Odd extension across θ = 0 -/

/-- The odd extension of f across the line θ = 0. -/
def oddExt (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := if q.2 ≤ 0 then -f (q.1, -q.2) else f q

/-- The reflection (ξ, θ) ↦ (ξ, −θ). -/
def refl : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma refl_apply (q : ℝ × ℝ) : refl q = (q.1, -q.2) := rfl

lemma oddExt_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (h0 : ∀ ξ, f (ξ, 0) = 0) :
    ContDiff ℝ 1 (oddExt f) := by
  have hdf := hf.differentiable one_ne_zero
  have e : oddExt f = fun y => if ContinuousLinearMap.snd ℝ ℝ ℝ y ≤ 0 then (fun y => -f (refl y)) y
      else f y := rfl
  have hD : ∀ y, fderiv ℝ (fun y => -f (refl y)) y = -((fderiv ℝ f (refl y)).comp refl) := fun y =>
    (((hdf (refl y)).hasFDerivAt.comp y refl.hasFDerivAt).neg).fderiv
  rw [e]
  refine glue_contDiff _ (hf.comp refl.contDiff).neg hf ?_ ?_
  · rintro ⟨a, b⟩ hb
    simp only [ContinuousLinearMap.coe_snd'] at hb
    subst hb
    simp [refl_apply, h0]
  · rintro ⟨a, b⟩ hb
    simp only [ContinuousLinearMap.coe_snd'] at hb
    subst hb
    have hz : fderiv ℝ f (a, 0) (1, 0) = 0 :=
      fderiv_apply_fst (hdf _) (by simp only [h0]; exact hasDerivAt_const a 0)
    rw [hD]
    refine clm_ext ?_ ?_
    · simp [refl_apply, hz]
    · simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, refl_apply, neg_zero]
      have : ((0 : ℝ), -(1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by simp
      rw [this, map_neg, neg_neg]

/-! ## Gluing to zero across the wall ξ = 0 -/

/-- Zero for ξ ≤ 0, K for ξ > 0. -/
def wallExt (K : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := if q.1 ≤ 0 then 0 else K q

lemma wallExt_eq (K : ℝ × ℝ → ℝ) : wallExt K = fun y =>
    if ContinuousLinearMap.fst ℝ ℝ ℝ y ≤ 0 then (fun _ => (0 : ℝ)) y else K y := rfl

lemma wallExt_contDiff {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 1 K) (h0 : ∀ θ, K (0, θ) = 0)
    (hd : ∀ θ, fderiv ℝ K (0, θ) = 0) : ContDiff ℝ 1 (wallExt K) := by
  rw [wallExt_eq]
  refine glue_contDiff _ contDiff_const hK ?_ ?_
  · rintro ⟨a, b⟩ ha
    simp only [ContinuousLinearMap.coe_fst'] at ha
    subst ha
    exact (h0 b).symm
  · rintro ⟨a, b⟩ ha
    simp only [ContinuousLinearMap.coe_fst'] at ha
    subst ha
    rw [hd b, fderiv_const_apply]

lemma wallExt_fderiv {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ 1 K) (h0 : ∀ θ, K (0, θ) = 0)
    (hd : ∀ θ, fderiv ℝ K (0, θ) = 0) {q : ℝ × ℝ} (hq : q.1 ≤ 0) : fderiv ℝ (wallExt K) q = 0 := by
  have H := glue_hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ) (differentiable_const (0 : ℝ))
    (hK.differentiable one_ne_zero) ?_ ?_ q
  · rw [wallExt_eq, H.fderiv]
    simp only [ContinuousLinearMap.coe_fst']
    rw [if_pos hq, fderiv_const_apply]
  · rintro ⟨a, b⟩ ha
    simp only [ContinuousLinearMap.coe_fst'] at ha
    subst ha
    exact (h0 b).symm
  · rintro ⟨a, b⟩ ha
    simp only [ContinuousLinearMap.coe_fst'] at ha
    subst ha
    rw [hd b, fderiv_const_apply]


/-! ## The two charts -/

section Charts
variable (l : ℝ)

/-- p = `matched l` as a function on ℝ². -/
def pm (q : ℝ × ℝ) : ℝ := Base.matched l q.1 q.2
/-- −p(ξ, π − φ): p seen from the ray θ = π. -/
def pr (q : ℝ × ℝ) : ℝ := -Base.matched l q.1 (π - q.2)

/-- e^ξ sin θ + q₁(ξ, θ). -/
def K₁ (q : ℝ × ℝ) : ℝ := Real.exp q.1 * Real.sin q.2 + oddExt (pm l) q
/-- −e^ξ sin φ + q₂(ξ, φ). -/
def K₂ (q : ℝ × ℝ) : ℝ := -(Real.exp q.1 * Real.sin q.2) + oddExt (pr l) q
def H₁ : ℝ × ℝ → ℝ := wallExt (K₁ l)
def H₂ : ℝ × ℝ → ℝ := wallExt (K₂ l)
end Charts

section Knots
variable (hR : Base.RadialKnotsData) (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i)
  (hW : Base.WallKnotData) (hX : Base.AxisKnotData)
include hR hA

lemma pm_contDiff (l : ℝ) : ContDiff ℝ 1 (pm l) := Base.matched_contDiff hR hA l

lemma pr_contDiff (l : ℝ) : ContDiff ℝ 1 (pr l) :=
  ((Base.matched_contDiff hR hA l).comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))).neg

lemma K₁_contDiff (l : ℝ) : ContDiff ℝ 1 (K₁ l) :=
  ((Real.contDiff_exp.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)).add
    (oddExt_contDiff (pm_contDiff hR hA l) fun ξ => Base.matched_axis_zero hA l ξ)

include hX in
lemma K₂_contDiff (l : ℝ) : ContDiff ℝ 1 (K₂ l) :=
  ((Real.contDiff_exp.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)).neg.add
    (oddExt_contDiff (pr_contDiff hR hA l) fun ξ => by
      simp only [pr, sub_zero, Base.matched_axis_pi hA hX, neg_zero])

omit hA in
include hW in
lemma K₁_wall (l θ : ℝ) : K₁ l (0, θ) = 0 := by
  show Real.exp 0 * Real.sin θ + (if θ ≤ 0 then -Base.matched l 0 (-θ) else Base.matched l 0 θ) = 0
  split_ifs <;> simp [Base.matched_wall hR hW, Real.sin_neg]

omit hA in
include hW in
lemma K₂_wall (l φ : ℝ) : K₂ l (0, φ) = 0 := by
  show -(Real.exp 0 * Real.sin φ) +
    (if φ ≤ 0 then - -Base.matched l 0 (π - -φ) else -Base.matched l 0 (π - φ)) = 0
  have hs : Real.sin (π - -φ) = -Real.sin φ := by rw [sub_neg_eq_add, add_comm, Real.sin_add_pi]
  split_ifs
  · rw [Base.matched_wall hR hW, hs]; simp
  · rw [Base.matched_wall hR hW, Real.sin_pi_sub]; simp

omit hA in
include hW in
lemma K₁_dwall (l θ : ℝ) : HasDerivAt (fun t => K₁ l (t, θ)) 0 0 := by
  have he : HasDerivAt (fun t => Real.exp t * Real.sin θ) (Real.exp 0 * Real.sin θ) 0 :=
    (Real.hasDerivAt_exp 0).mul_const _
  have hO : HasDerivAt (fun t => oddExt (pm l) (t, θ)) (-Real.sin θ) 0 := by
    by_cases hθ : θ ≤ 0
    · have e : (fun t => oddExt (pm l) (t, θ)) = fun t => -Base.matched l t (-θ) := funext fun t => by
        show (if θ ≤ 0 then -Base.matched l t (-θ) else Base.matched l t θ) = _
        rw [if_pos hθ]
      rw [e]
      exact (Base.matched_wall_deriv hR hW l (-θ)).neg.congr_deriv (by simp [Real.sin_neg])
    · have e : (fun t => oddExt (pm l) (t, θ)) = fun t => Base.matched l t θ := funext fun t => by
        show (if θ ≤ 0 then -Base.matched l t (-θ) else Base.matched l t θ) = _
        rw [if_neg hθ]
      rw [e]
      exact Base.matched_wall_deriv hR hW l θ
  exact (he.add hO).congr_deriv (by simp)

omit hA in
include hW in
lemma K₂_dwall (l φ : ℝ) : HasDerivAt (fun t => K₂ l (t, φ)) 0 0 := by
  have he : HasDerivAt (fun t => -(Real.exp t * Real.sin φ)) (-(Real.exp 0 * Real.sin φ)) 0 :=
    ((Real.hasDerivAt_exp 0).mul_const _).neg
  have hs : Real.sin (π - -φ) = -Real.sin φ := by rw [sub_neg_eq_add, add_comm, Real.sin_add_pi]
  have hO : HasDerivAt (fun t => oddExt (pr l) (t, φ)) (Real.sin φ) 0 := by
    by_cases hφ : φ ≤ 0
    · have e : (fun t => oddExt (pr l) (t, φ)) = fun t => Base.matched l t (π - -φ) := funext fun t => by
        show (if φ ≤ 0 then - -Base.matched l t (π - -φ) else -Base.matched l t (π - φ)) = _
        rw [if_pos hφ, neg_neg]
      rw [e]
      exact (Base.matched_wall_deriv hR hW l (π - -φ)).congr_deriv (by rw [hs, neg_neg])
    · have e : (fun t => oddExt (pr l) (t, φ)) = fun t => -Base.matched l t (π - φ) := funext fun t => by
        show (if φ ≤ 0 then - -Base.matched l t (π - -φ) else -Base.matched l t (π - φ)) = _
        rw [if_neg hφ]
      rw [e]
      exact (Base.matched_wall_deriv hR hW l (π - φ)).neg.congr_deriv (by rw [Real.sin_pi_sub, neg_neg])
  exact (he.add hO).congr_deriv (by simp)

include hW in
lemma K₁_fwall (l θ : ℝ) : fderiv ℝ (K₁ l) (0, θ) = 0 := by
  have hd := ((K₁_contDiff hR hA l).differentiable one_ne_zero) (0, θ)
  refine clm_ext ?_ ?_
  · rw [fderiv_apply_fst hd (K₁_dwall hR hW l θ), ContinuousLinearMap.zero_apply]
  · have e : (fun t => K₁ l (0, t)) = fun _ => 0 := funext fun t => K₁_wall hR hW l t
    rw [fderiv_apply_snd hd (d := 0) (by rw [e]; exact hasDerivAt_const θ 0),
      ContinuousLinearMap.zero_apply]

include hW hX in
lemma K₂_fwall (l φ : ℝ) : fderiv ℝ (K₂ l) (0, φ) = 0 := by
  have hd := ((K₂_contDiff hR hA hX l).differentiable one_ne_zero) (0, φ)
  refine clm_ext ?_ ?_
  · rw [fderiv_apply_fst hd (K₂_dwall hR hW l φ), ContinuousLinearMap.zero_apply]
  · have e : (fun t => K₂ l (0, t)) = fun _ => 0 := funext fun t => K₂_wall hR hW l t
    rw [fderiv_apply_snd hd (d := 0) (by rw [e]; exact hasDerivAt_const φ 0),
      ContinuousLinearMap.zero_apply]

include hW in
lemma H₁_contDiff (l : ℝ) : ContDiff ℝ 1 (H₁ l) :=
  wallExt_contDiff (K₁_contDiff hR hA l) (K₁_wall hR hW l) (K₁_fwall hR hA hW l)

include hW hX in
lemma H₂_contDiff (l : ℝ) : ContDiff ℝ 1 (H₂ l) :=
  wallExt_contDiff (K₂_contDiff hR hA hX l) (K₂_wall hR hW l) (K₂_fwall hR hA hW hX l)

end Knots


/-! ## Polar charts -/

/-- z = x₁ + i x₂. -/
def zc : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap

lemma zc_re (x : ℝ × ℝ) : (zc x).re = x.1 := by
  simp [zc, Complex.equivRealProdCLM_symm_apply]

lemma zc_im (x : ℝ × ℝ) : (zc x).im = x.2 := by
  simp [zc, Complex.equivRealProdCLM_symm_apply]

lemma zc_norm (x : ℝ × ℝ) : ‖zc x‖ = Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, zc_re, zc_im]

/-- (log r, arg z). -/
def φ₁ (x : ℝ × ℝ) : ℝ × ℝ := (Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)), Complex.arg (zc x))
/-- (log r, arg (−z)). -/
def φ₂ (x : ℝ × ℝ) : ℝ × ℝ := (Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)), Complex.arg (-zc x))

lemma logr_contDiffAt {x : ℝ × ℝ} (hr : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) :
    ContDiffAt ℝ 1 (fun x : ℝ × ℝ => Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) x :=
  (Real.contDiffAt_log.2 hr.ne').comp x
    (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt (Real.sqrt_pos.1 hr).ne')

lemma arg_contDiffAt (f : ℝ × ℝ →L[ℝ] ℂ) {x : ℝ × ℝ} (hx : f x ∈ Complex.slitPlane) :
    ContDiffAt ℝ 1 (fun x => Complex.arg (f x)) x := by
  have e : (fun x => Complex.arg (f x)) = fun x => Complex.imCLM (Complex.log (f x)) :=
    funext fun x => by rw [Complex.imCLM_apply, Complex.log_im]
  rw [e]
  exact Complex.imCLM.contDiff.contDiffAt.comp x
    (((Complex.contDiffAt_log hx).restrict_scalars ℝ).comp x f.contDiff.contDiffAt)

lemma φ₁_contDiffAt {x : ℝ × ℝ} (hr : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2))
    (hs : zc x ∈ Complex.slitPlane) : ContDiffAt ℝ 1 φ₁ x :=
  (logr_contDiffAt hr).prodMk (arg_contDiffAt zc hs)

lemma φ₂_contDiffAt {x : ℝ × ℝ} (hr : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2))
    (hs : -zc x ∈ Complex.slitPlane) : ContDiffAt ℝ 1 φ₂ x :=
  (logr_contDiffAt hr).prodMk (arg_contDiffAt (-zc) hs)

/-! ## The stream in the two charts -/

lemma stream_eq₁ (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (l : ℝ) (x : ℝ × ℝ) :
    baseStream l x = H₁ l (φ₁ x) := by
  have hn := zc_norm x
  show (if Real.sqrt (x.1 ^ 2 + x.2 ^ 2) ≤ 1 then 0 else
      x.2 + (if x.2 < 0 then -Base.matched l (Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)))
        (Real.arccos (x.1 / Real.sqrt (x.1 ^ 2 + x.2 ^ 2)))
      else Base.matched l (Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)))
        (Real.arccos (x.1 / Real.sqrt (x.1 ^ 2 + x.2 ^ 2))))) =
    (if Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ≤ 0 then 0 else
      K₁ l (Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)), Complex.arg (zc x)))
  have hr0 : 0 ≤ Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := Real.sqrt_nonneg _
  generalize Real.sqrt (x.1 ^ 2 + x.2 ^ 2) = r at hn hr0 ⊢
  by_cases h1 : r ≤ 1
  · rw [if_pos h1, if_pos (Real.log_nonpos hr0 h1)]
  · have h1' : 1 < r := not_le.1 h1
    have hrp : 0 < r := by linarith
    rw [if_neg h1, if_neg (not_le.2 (Real.log_pos h1'))]
    show _ = Real.exp (Real.log r) * Real.sin (Complex.arg (zc x)) +
      oddExt (pm l) (Real.log r, Complex.arg (zc x))
    have hs : r * Real.sin (Complex.arg (zc x)) = x.2 := by
      rw [← hn, Complex.norm_mul_sin_arg, zc_im]
    rw [Real.exp_log hrp, hs]
    congr 1
    have hz0 : zc x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hn
      linarith
    show _ = (if Complex.arg (zc x) ≤ 0 then -Base.matched l (Real.log r) (-Complex.arg (zc x))
      else Base.matched l (Real.log r) (Complex.arg (zc x)))
    by_cases hy : x.2 < 0
    · have ha : Complex.arg (zc x) = -Real.arccos (x.1 / r) := by
        rw [Complex.arg_of_im_neg (by rwa [zc_im]), zc_re, hn]
      have hneg : Complex.arg (zc x) ≤ 0 := by
        rw [ha]
        exact neg_nonpos.2 (Real.arccos_nonneg _)
      rw [if_pos hy, if_pos hneg, ha, neg_neg]
    · have ha : Complex.arg (zc x) = Real.arccos (x.1 / r) := by
        rw [Complex.arg_of_im_nonneg_of_ne_zero (by rw [zc_im]; exact not_lt.1 hy) hz0, zc_re, hn]
      rw [if_neg hy, ha]
      split_ifs with h
      · have h0 : Real.arccos (x.1 / r) = 0 := le_antisymm h (Real.arccos_nonneg _)
        rw [h0, neg_zero, Base.matched_axis_zero hA, neg_zero]
      · rfl

lemma stream_eq₂ (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (hX : Base.AxisKnotData)
    (l : ℝ) {x : ℝ × ℝ} (hx1 : x.1 < 0) : baseStream l x = H₂ l (φ₂ x) := by
  have hn := zc_norm x
  show (if Real.sqrt (x.1 ^ 2 + x.2 ^ 2) ≤ 1 then 0 else
      x.2 + (if x.2 < 0 then -Base.matched l (Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)))
        (Real.arccos (x.1 / Real.sqrt (x.1 ^ 2 + x.2 ^ 2)))
      else Base.matched l (Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)))
        (Real.arccos (x.1 / Real.sqrt (x.1 ^ 2 + x.2 ^ 2))))) =
    (if Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ≤ 0 then 0 else
      K₂ l (Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)), Complex.arg (-zc x)))
  have hr0 : 0 ≤ Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := Real.sqrt_nonneg _
  generalize Real.sqrt (x.1 ^ 2 + x.2 ^ 2) = r at hn hr0 ⊢
  by_cases h1 : r ≤ 1
  · rw [if_pos h1, if_pos (Real.log_nonpos hr0 h1)]
  · have h1' : 1 < r := not_le.1 h1
    have hrp : 0 < r := by linarith
    rw [if_neg h1, if_neg (not_le.2 (Real.log_pos h1'))]
    show _ = -(Real.exp (Real.log r) * Real.sin (Complex.arg (-zc x))) +
      oddExt (pr l) (Real.log r, Complex.arg (-zc x))
    have hs : r * Real.sin (Complex.arg (-zc x)) = -x.2 := by
      rw [← hn, ← norm_neg, Complex.norm_mul_sin_arg, Complex.neg_im, zc_im]
    rw [Real.exp_log hrp, hs, neg_neg]
    congr 1
    have hz0 : -zc x ≠ 0 := by
      intro h
      rw [← norm_neg, h, norm_zero] at hn
      linarith
    have hre : (-zc x).re = -x.1 := by rw [Complex.neg_re, zc_re]
    have him : (-zc x).im = -x.2 := by rw [Complex.neg_im, zc_im]
    have hnn : ‖-zc x‖ = r := by rw [norm_neg, hn]
    show _ = (if Complex.arg (-zc x) ≤ 0 then - -Base.matched l (Real.log r) (π - -Complex.arg (-zc x))
      else -Base.matched l (Real.log r) (π - Complex.arg (-zc x)))
    rcases lt_trichotomy x.2 0 with hy | hy | hy
    · -- im(−z) > 0: arg(−z) = π − arccos(x₁/r)
      have ha : Complex.arg (-zc x) = π - Real.arccos (x.1 / r) := by
        rw [Complex.arg_of_im_nonneg_of_ne_zero (by rw [him]; linarith) hz0, hre, hnn, neg_div,
          Real.arccos_neg]
      have hc : Real.arccos (x.1 / r) = π - Complex.arg (-zc x) := by rw [ha]; ring
      rw [if_pos hy, hc]
      split_ifs with h
      · have h0 : Complex.arg (-zc x) = 0 := le_antisymm h (by
          rw [ha]; linarith [Real.arccos_le_pi (x.1 / r)])
        rw [h0, sub_zero, neg_zero, sub_zero, Base.matched_axis_pi hA hX, neg_zero, neg_zero]
      · rfl
    · -- on the negative axis: arg(−z) = 0, arccos(x₁/r) = π
      have h0 : Complex.arg (-zc x) = 0 :=
        Complex.arg_eq_zero_iff.2 ⟨by rw [hre]; linarith, by rw [him, hy, neg_zero]⟩
      have ha : Complex.arg (-zc x) = π - Real.arccos (x.1 / r) := by
        rw [Complex.arg_of_im_nonneg_of_ne_zero (by rw [him, hy, neg_zero]) hz0, hre, hnn, neg_div,
          Real.arccos_neg]
      have hc : Real.arccos (x.1 / r) = π := by linarith
      rw [if_neg (not_lt.2 hy.ge), hc, if_pos h0.le, h0, neg_zero, sub_zero, neg_neg]
    · -- im(−z) < 0: arg(−z) = arccos(x₁/r) − π < 0
      have ha : Complex.arg (-zc x) = -(π - Real.arccos (x.1 / r)) := by
        rw [Complex.arg_of_im_neg (by rw [him]; linarith), hre, hnn, neg_div, Real.arccos_neg]
      have hneg : Complex.arg (-zc x) ≤ 0 :=
        (Complex.arg_neg_iff.2 (by rw [him]; linarith)).le
      have hc : Real.arccos (x.1 / r) = π - -Complex.arg (-zc x) := by rw [ha]; ring
      rw [if_neg (not_lt.2 hy.le), if_pos hneg, neg_neg, hc]

/-! ## The theorems -/

lemma radius_continuous : Continuous fun x : ℝ × ℝ => Real.sqrt (x.1 ^ 2 + x.2 ^ 2) :=
  ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt

lemma zero_near (l : ℝ) {x : ℝ × ℝ} (h1 : Real.sqrt (x.1 ^ 2 + x.2 ^ 2) < 1) :
    baseStream l =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt radius_continuous continuous_const).mem_nhds h1] with y hy
  show (if Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ≤ 1 then 0 else _) = 0
  rw [if_pos (le_of_lt hy)]

lemma near₂ (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (hX : Base.AxisKnotData)
    (l : ℝ) {x : ℝ × ℝ} (hx1 : x.1 < 0) : baseStream l =ᶠ[𝓝 x] fun y => H₂ l (φ₂ y) := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx1] with y hy
  exact stream_eq₂ hA hX l hy

lemma off_slit {x : ℝ × ℝ} (hr : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) (hs : zc x ∉ Complex.slitPlane) :
    x.1 < 0 := by
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not, zc_re, zc_im] at hs
  rcases hs.1.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [h, hs.2] at hr
    norm_num at hr

lemma neg_mem_slit {x : ℝ × ℝ} (hx1 : x.1 < 0) : -zc x ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (by rw [Complex.neg_re, zc_re]; linarith))

/-- **The Cartesian base stream is C¹ on ℝ²**, given the knot data. -/
theorem baseStream_contDiff (hR : Base.RadialKnotsData)
    (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (hW : Base.WallKnotData)
    (hX : Base.AxisKnotData) (l : ℝ) : ContDiff ℝ 1 (baseStream l) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h1 : Real.sqrt (x.1 ^ 2 + x.2 ^ 2) < 1
  · exact contDiffAt_const.congr_of_eventuallyEq (zero_near l h1)
  · have hr : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by linarith [not_lt.1 h1]
    by_cases hs : zc x ∈ Complex.slitPlane
    · rw [show baseStream l = H₁ l ∘ φ₁ from funext (stream_eq₁ hA l)]
      exact (H₁_contDiff hR hA hW l).contDiffAt.comp x (φ₁_contDiffAt hr hs)
    · have hx1 := off_slit hr hs
      exact ((H₂_contDiff hR hA hW hX l).contDiffAt.comp x
        (φ₂_contDiffAt hr (neg_mem_slit hx1))).congr_of_eventuallyEq (near₂ hA hX l hx1)

/-- **The gradient of the base stream vanishes on the closed unit disc**, given the knot data. -/
theorem baseStream_fderiv_disc (hR : Base.RadialKnotsData)
    (hA : ∀ i, 2 ≤ i → i < 186 → Base.AngularKnotsData i) (hW : Base.WallKnotData)
    (hX : Base.AxisKnotData) (l : ℝ) (x : ℝ × ℝ) (hx : radius x ≤ 1) :
    fderiv ℝ (baseStream l) x = 0 := by
  have hx' : Real.sqrt (x.1 ^ 2 + x.2 ^ 2) ≤ 1 := hx
  rcases hx'.lt_or_eq with h1 | h1
  · rw [(zero_near l h1).fderiv_eq, fderiv_const_apply]
  · have hr : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by rw [h1]; norm_num
    have hlog : ∀ φ : ℝ × ℝ → ℝ × ℝ, (∀ y, (φ y).1 = Real.log (Real.sqrt (y.1 ^ 2 + y.2 ^ 2))) →
        (φ x).1 ≤ 0 := fun φ hφ => by rw [hφ, h1, Real.log_one]
    by_cases hs : zc x ∈ Complex.slitPlane
    · rw [show baseStream l = H₁ l ∘ φ₁ from funext (stream_eq₁ hA l),
        fderiv_comp x ((H₁_contDiff hR hA hW l).differentiable one_ne_zero _)
          ((φ₁_contDiffAt hr hs).differentiableAt one_ne_zero),
        show H₁ l = wallExt (K₁ l) from rfl,
        wallExt_fderiv (K₁_contDiff hR hA l) (K₁_wall hR hW l) (K₁_fwall hR hA hW l)
          (hlog φ₁ fun _ => rfl), ContinuousLinearMap.zero_comp]
    · have hx1 := off_slit hr hs
      rw [(near₂ hA hX l hx1).fderiv_eq,
        show (fun y => H₂ l (φ₂ y)) = H₂ l ∘ φ₂ from rfl,
        fderiv_comp x ((H₂_contDiff hR hA hW hX l).differentiable one_ne_zero _)
          ((φ₂_contDiffAt hr (neg_mem_slit hx1)).differentiableAt one_ne_zero),
        show H₂ l = wallExt (K₂ l) from rfl,
        wallExt_fderiv (K₂_contDiff hR hA hX l) (K₂_wall hR hW l) (K₂_fwall hR hA hW hX l)
          (hlog φ₂ fun _ => rfl), ContinuousLinearMap.zero_comp]

#print axioms baseStream_contDiff
#print axioms baseStream_fderiv_disc

end Karman.Wake.BaseStream
