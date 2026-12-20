import Karman.VKappa
import Karman.StreamHyp

/-!
# The curl of a log-polar stream is a Lipschitz solenoidal trial field

Part A of `notes/lean/trial-layer-spec.md`.

* `curlOf c ψ` is `c` times the rotated gradient `∇^⊥ψ = (∂₂ψ, −∂₁ψ)` of a stream
  `ψ : Point → ℂ` (the convention of `VK.curlField`).
* `curlOf_lipSol`: if `ψ` is differentiable, `Dψ` is Lipschitz, and `Dψ = 0` on `radius ≤ 1`
  and on `radius ≥ R`, then `curlOf c ψ` is a Lipschitz trial field (`VK.LipSol`). The
  divergence is `c (∂₁∂₂ψ − ∂₂∂₁ψ)`, zero wherever `Dψ` is differentiable (symmetry of second
  derivatives), hence almost everywhere by Rademacher's theorem.
* `liftStream Ψ c₀ p = Ψ (log z)`, `z = p₁ + i p₂` (and `c₀` at `z = 0`), the planar stream of a
  log-polar stream `Ψ`. Under `StreamHyp Ψ c₀ ξL` it is differentiable everywhere, with
  `Dψ(p) = DΨ(w) ∘ (z⁻¹ ·) ∘ toC` for every `w` with `exp w = z`, a Lipschitz derivative, and
  `Dψ = 0` on `radius ≤ 1` and on `radius ≥ exp ξL`.
* `streamField`: the trial field `curlOf (√2)⁻¹ (liftStream Ψ c₀)` as an element of
  `VK.TestSol κ`; it is nonzero whenever `liftStream` is not constant, and a concrete
  `StreamHyp` stream (`ctrlStream`, a bump in `Re w`) has nonzero `streamField`.

Route (as in the note): near any `z₀ ≠ 0`, `log z ≡ w₀ + log (z₀⁻¹ z)` modulo `2πi`, so by
periodicity the stream is `Ψ (w₀ + log (z₀⁻¹ z))` near `z₀`, and no angle is differentiated.
The Lipschitz bound for `Dψ` on `|z| ≥ 1` uses `|log (1 + u)| ≤ (3/2)|u|` for `|u| ≤ 1/2`;
points far apart use `‖Dψ‖ ≤ M`; a point in the disc is compared with the radial projection
of the other point.
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Set Filter Function
open scoped Topology NNReal

/-! ## A1, A2: the rotated gradient of a stream -/

/-- `c` times the rotated gradient `(∂₂ψ, −∂₁ψ)` of a stream `ψ`. -/
def curlOf (c : ℂ) (ψ : Point → ℂ) : Field ℂ := fun p k =>
  c * (if k = 0 then fderiv ℝ ψ p (axis 1) else -fderiv ℝ ψ p (axis 0))

/-- The linear map `L ↦ c (L e₂, −L e₁)`. -/
def curlCLM (c : ℂ) : (Point →L[ℝ] ℂ) →L[ℝ] (Idx → ℂ) :=
  ContinuousLinearMap.pi fun k => c • (if k = 0 then ContinuousLinearMap.apply ℝ ℂ (axis 1)
    else -ContinuousLinearMap.apply ℝ ℂ (axis 0))

lemma curlCLM_apply (c : ℂ) (L : Point →L[ℝ] ℂ) (k : Idx) :
    curlCLM c L k = c * (if k = 0 then L (axis 1) else -L (axis 0)) := by
  by_cases hk : k = 0 <;> simp [curlCLM, hk]

lemma curlOf_eq (c : ℂ) (ψ : Point → ℂ) : curlOf c ψ = fun p => curlCLM c (fderiv ℝ ψ p) := by
  funext p k
  rw [curlCLM_apply]
  rfl

/-- The sup norm of a point is at most its Euclidean radius. -/
lemma norm_le_radius (p : Point) : ‖p‖ ≤ radius p := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  unfold radius
  exact max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

/-- Divergence of `curlOf` at a point where `Dψ` is differentiable. -/
lemma curlOf_div (c : ℂ) {ψ : Point → ℂ} (hd : Differentiable ℝ ψ) {x : Point}
    (hx : DifferentiableAt ℝ (fderiv ℝ ψ) x) :
    partialD 0 (curlOf c ψ) x 0 + partialD 1 (curlOf c ψ) x 1 = 0 := by
  have hsym := second_derivative_symmetric_of_eventually (f := ψ) (f' := fderiv ℝ ψ)
    (Eventually.of_forall fun y => (hd y).hasFDerivAt) hx.hasFDerivAt (axis 0) (axis 1)
  have hD : fderiv ℝ (curlOf c ψ) x = (curlCLM c).comp (fderiv ℝ (fderiv ℝ ψ) x) := by
    rw [curlOf_eq]
    exact ((curlCLM c).hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  simp only [partialD, hD, ContinuousLinearMap.comp_apply, curlCLM_apply, ↓reduceIte,
    if_neg (show (1 : Idx) ≠ 0 by decide)]
  rw [hsym]
  ring

/-- A2. The rotated gradient of a `C^{1,1}` stream whose derivative vanishes on the closed unit
disc and outside a ball is a Lipschitz trial field. -/
theorem curlOf_lipSol (c : ℂ) {ψ : Point → ℂ} {K : ℝ≥0} {R : ℝ}
    (hd : Differentiable ℝ ψ) (hK : LipschitzWith K (fderiv ℝ ψ))
    (h1 : ∀ p, radius p ≤ 1 → fderiv ℝ ψ p = 0)
    (hR : ∀ p, R ≤ radius p → fderiv ℝ ψ p = 0) : VK.LipSol (curlOf c ψ) := by
  have hz : ∀ p, fderiv ℝ ψ p = 0 → curlOf c ψ p = 0 := fun p hp => by
    rw [curlOf_eq]
    simp [hp]
  refine ⟨⟨‖curlCLM c‖₊ * K, ?_⟩, ?_, ?_, ?_⟩
  · rw [curlOf_eq]
    exact (curlCLM c).lipschitz.comp hK
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Point) R) fun p hp => hz p (hR p ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hp
    exact hp.le.trans (norm_le_radius p)
  · intro p hp
    have hp' : ¬ 1 < radius p := hp
    exact hz p (h1 p (not_lt.1 hp'))
  · refine ae_restrict_of_ae ?_
    filter_upwards [hK.ae_differentiableAt (μ := volume)] with x hx
    exact curlOf_div c hd hx

/-! ## A3: the planar stream of a log-polar stream -/

/-- The identification `(x₁, x₂) ↦ x₁ + i x₂`. -/
def toC : Point ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

lemma norm_toC (p : Point) : ‖toC p‖ = radius p := by
  show ‖Complex.equivRealProdCLM.symm p‖ = _
  rw [Complex.equivRealProdCLM_symm_apply, Complex.norm_add_mul_I]
  rfl

/-- The planar stream as a function of `z ∈ ℂ`. -/
def logLift (Ψ : ℂ → ℂ) (c₀ : ℂ) (z : ℂ) : ℂ := if z = 0 then c₀ else Ψ (Complex.log z)

/-- A3. The planar stream `ψ(p) = Ψ(log z)`, `z = p₁ + i p₂` (and `c₀` at the origin). -/
def liftStream (Ψ : ℂ → ℂ) (c₀ : ℂ) : Point → ℂ := fun p =>
  if toC p = 0 then c₀ else Ψ (Complex.log (toC p))

lemma liftStream_eq (Ψ : ℂ → ℂ) (c₀ : ℂ) : liftStream Ψ c₀ = logLift Ψ c₀ ∘ toC := rfl

/-- If `L` is Lipschitz, so is `x ↦ L (T x) ∘ T`. -/
lemma lipschitzWith_comp_right {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E →L[ℝ] F) {A : F → F →L[ℝ] G} {C : ℝ≥0} (hA : LipschitzWith C A) :
    LipschitzWith (C * ‖T‖₊ * ‖T‖₊) fun x => (A (T x)).comp T := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
  have h2 : ‖A (T p) - A (T q)‖ ≤ C * ‖T p - T q‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hA.dist_le_mul _ _
  have h3 : ‖T p - T q‖ ≤ ‖T‖ * ‖p - q‖ := by
    rw [← map_sub]
    exact T.le_opNorm _
  calc ‖(A (T p) - A (T q)).comp T‖ ≤ ‖A (T p) - A (T q)‖ * ‖T‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C * (‖T‖ * ‖p - q‖)) * ‖T‖ :=
        mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 C.coe_nonneg))
          (norm_nonneg _)
    _ = ↑(C * ‖T‖₊ * ‖T‖₊) * ‖p - q‖ := by
        push_cast
        ring

lemma fderiv_eq_zero_of_eventually {F : ℂ → ℂ} {w c : ℂ} (hF : ∀ᶠ v in 𝓝 w, F v = c) :
    fderiv ℝ F w = 0 := by
  rw [Filter.EventuallyEq.fderiv_eq (show F =ᶠ[𝓝 w] fun _ => c from hF)]
  exact fderiv_const_apply c

lemma norm_mul_inv_le {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖ContinuousLinearMap.mul ℝ ℂ z⁻¹‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz)

/-! ## A4: the stream under `StreamHyp` -/

namespace StreamHyp
variable {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ}

lemma continuous_fderiv (h : StreamHyp Ψ c₀ ξL) : Continuous (fderiv ℝ Ψ) := by
  obtain ⟨K, hK⟩ := h.lip
  exact hK.continuous

lemma periodic_int (h : StreamHyp Ψ c₀ ξL) (n : ℤ) (w : ℂ) :
    Ψ (w + n * (2 * Real.pi * Complex.I)) = Ψ w :=
  Function.Periodic.int_mul (f := Ψ) (c := 2 * Real.pi * Complex.I) h.periodic n w

/-- The stream is single valued: `Ψ (log z) = Ψ w` for every logarithm `w` of `z`. -/
lemma eq_of_exp (h : StreamHyp Ψ c₀ ξL) {z w : ℂ} (hz : z ≠ 0) (hw : Complex.exp w = z) :
    Ψ (Complex.log z) = Ψ w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((Complex.exp_log hz).trans hw.symm)
  rw [hn]
  exact h.periodic_int n w

/-- `DΨ = 0` on the closed half-plane `Re w ≤ 0`. -/
lemma fderiv_wall (h : StreamHyp Ψ c₀ ξL) {w : ℂ} (hw : w.re ≤ 0) : fderiv ℝ Ψ w = 0 := by
  have hc : Tendsto (fun t : ℝ => fderiv ℝ Ψ (w - t)) (𝓝[>] 0) (𝓝 (fderiv ℝ Ψ w)) := by
    have hcont : Continuous fun t : ℝ => fderiv ℝ Ψ (w - t) :=
      h.continuous_fderiv.comp (continuous_const.sub Complex.continuous_ofReal)
    have := hcont.tendsto 0
    simp only [Complex.ofReal_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have he : (fun t : ℝ => fderiv ℝ Ψ (w - t)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hlt : (w - (t : ℂ)).re < 0 := by
      rw [Complex.sub_re, Complex.ofReal_re]
      linarith [show (0 : ℝ) < t from ht]
    apply fderiv_eq_zero_of_eventually (c := c₀)
    filter_upwards [(Complex.continuous_re.tendsto _).eventually (eventually_lt_nhds hlt)]
      with v hv
    exact h.wall v hv.le
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' he.symm)

/-- `DΨ = 0` on the closed half-plane `Re w ≥ ξL`. -/
lemma fderiv_far (h : StreamHyp Ψ c₀ ξL) {w : ℂ} (hw : ξL ≤ w.re) : fderiv ℝ Ψ w = 0 := by
  have hc : Tendsto (fun t : ℝ => fderiv ℝ Ψ (w + t)) (𝓝[>] 0) (𝓝 (fderiv ℝ Ψ w)) := by
    have hcont : Continuous fun t : ℝ => fderiv ℝ Ψ (w + t) :=
      h.continuous_fderiv.comp (continuous_const.add Complex.continuous_ofReal)
    have := hcont.tendsto 0
    simp only [Complex.ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have he : (fun t : ℝ => fderiv ℝ Ψ (w + t)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hlt : ξL < (w + (t : ℂ)).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [show (0 : ℝ) < t from ht]
    apply fderiv_eq_zero_of_eventually (c := 0)
    filter_upwards [(Complex.continuous_re.tendsto _).eventually (eventually_gt_nhds hlt)]
      with v hv
    exact h.far v hv.le
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' he.symm)

lemma logLift_disc (h : StreamHyp Ψ c₀ ξL) {z : ℂ} (hz : ‖z‖ ≤ 1) : logLift Ψ c₀ z = c₀ := by
  unfold logLift
  split_ifs with h0
  · rfl
  · exact h.wall _ (by rw [Complex.log_re]; exact Real.log_nonpos (norm_nonneg _) hz)

lemma logLift_eventually_zero (h : StreamHyp Ψ c₀ ξL) :
    logLift Ψ c₀ =ᶠ[𝓝 0] fun _ => c₀ := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with y hy
  exact h.logLift_disc (le_of_lt (mem_ball_zero_iff.1 hy))

/-- Near `z ≠ 0`, with `exp w = z`, the stream is `Ψ (w + log (z⁻¹ y))`. -/
lemma logLift_eventually (h : StreamHyp Ψ c₀ ξL) {z w : ℂ} (hz : z ≠ 0)
    (hw : Complex.exp w = z) :
    logLift Ψ c₀ =ᶠ[𝓝 z] fun y => Ψ (w + Complex.log (z⁻¹ * y)) := by
  have hmem : z⁻¹ * z ∈ Complex.slitPlane := by
    rw [inv_mul_cancel₀ hz]
    exact Complex.one_mem_slitPlane
  have hopen : ∀ᶠ y in 𝓝 z, z⁻¹ * y ∈ Complex.slitPlane :=
    ((continuous_const_mul z⁻¹).continuousAt (x := z)).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds hmem)
  filter_upwards [hopen] with y hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hzy : z⁻¹ * y ≠ 0 := mul_ne_zero (inv_ne_zero hz) hy0
  rw [logLift, if_neg hy0]
  apply h.eq_of_exp hy0
  rw [Complex.exp_add, hw, Complex.exp_log hzy, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- The derivative of the planar stream at `z ≠ 0`, for any logarithm `w` of `z`. -/
lemma hasFDerivAt_logLift (h : StreamHyp Ψ c₀ ξL) {z w : ℂ} (hz : z ≠ 0)
    (hw : Complex.exp w = z) :
    HasFDerivAt (logLift Ψ c₀) ((fderiv ℝ Ψ w).comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹)) z := by
  have hmem : z⁻¹ * z ∈ Complex.slitPlane := by
    rw [inv_mul_cancel₀ hz]
    exact Complex.one_mem_slitPlane
  have hlog : HasDerivAt Complex.log (z⁻¹ * z)⁻¹ (z⁻¹ * z) :=
    (Complex.hasStrictDerivAt_log hmem).hasDerivAt
  have hlin : HasFDerivAt (fun y : ℂ => z⁻¹ * y) (ContinuousLinearMap.mul ℝ ℂ z⁻¹) z := by
    have e : (fun y : ℂ => z⁻¹ * y) = ⇑(ContinuousLinearMap.mul ℝ ℂ z⁻¹) := by
      funext y
      simp
    rw [e]
    exact (ContinuousLinearMap.mul ℝ ℂ z⁻¹).hasFDerivAt
  have hg : HasFDerivAt (fun y => w + Complex.log (z⁻¹ * y))
      (ContinuousLinearMap.mul ℝ ℂ z⁻¹) z := by
    have := (hlog.comp_hasFDerivAt z hlin).const_add w
    rw [inv_mul_cancel₀ hz, inv_one, one_smul] at this
    exact this
  have hgz : w + Complex.log (z⁻¹ * z) = w := by
    rw [inv_mul_cancel₀ hz, Complex.log_one, add_zero]
  have hΨ : HasFDerivAt Ψ (fderiv ℝ Ψ w) (w + Complex.log (z⁻¹ * z)) := by
    rw [hgz]
    exact (h.diff w).hasFDerivAt
  exact (hΨ.comp z hg).congr_of_eventuallyEq (h.logLift_eventually hz hw)

lemma fderiv_logLift (h : StreamHyp Ψ c₀ ξL) {z w : ℂ} (hz : z ≠ 0) (hw : Complex.exp w = z) :
    fderiv ℝ (logLift Ψ c₀) z = (fderiv ℝ Ψ w).comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹) :=
  (h.hasFDerivAt_logLift hz hw).fderiv

lemma differentiable_logLift (h : StreamHyp Ψ c₀ ξL) : Differentiable ℝ (logLift Ψ c₀) :=
  fun z => by
    by_cases h0 : z = 0
    · subst h0
      exact ((hasFDerivAt_const c₀ (0 : ℂ)).congr_of_eventuallyEq
        h.logLift_eventually_zero).differentiableAt
    · exact (h.hasFDerivAt_logLift h0 (Complex.exp_log h0)).differentiableAt

lemma fderiv_logLift_disc (h : StreamHyp Ψ c₀ ξL) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    fderiv ℝ (logLift Ψ c₀) z = 0 := by
  by_cases h0 : z = 0
  · subst h0
    rw [h.logLift_eventually_zero.fderiv_eq]
    exact fderiv_const_apply c₀
  · rw [h.fderiv_logLift h0 (Complex.exp_log h0),
      h.fderiv_wall (by rw [Complex.log_re]; exact Real.log_nonpos (norm_nonneg _) hz)]
    exact ContinuousLinearMap.zero_comp _

lemma fderiv_logLift_far (h : StreamHyp Ψ c₀ ξL) {z : ℂ} (hz : Real.exp ξL ≤ ‖z‖) :
    fderiv ℝ (logLift Ψ c₀) z = 0 := by
  have hpos : 0 < ‖z‖ := (Real.exp_pos ξL).trans_le hz
  have h0 : z ≠ 0 := norm_pos_iff.1 hpos
  rw [h.fderiv_logLift h0 (Complex.exp_log h0),
    h.fderiv_far (by rw [Complex.log_re]; exact (Real.le_log_iff_exp_le hpos).2 hz)]
  exact ContinuousLinearMap.zero_comp _

lemma norm_fderiv_logLift_le (h : StreamHyp Ψ c₀ ξL) {M : ℝ} (hM : ∀ w, ‖fderiv ℝ Ψ w‖ ≤ M)
    (z : ℂ) : ‖fderiv ℝ (logLift Ψ c₀) z‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · rw [h.fderiv_logLift_disc hz, norm_zero]
    exact hM0
  · have h0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
    rw [h.fderiv_logLift h0 (Complex.exp_log h0)]
    calc _ ≤ ‖fderiv ℝ Ψ (Complex.log z)‖ * ‖ContinuousLinearMap.mul ℝ ℂ z⁻¹‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * 1 := mul_le_mul (hM _) (norm_mul_inv_le hz.le) (norm_nonneg _) hM0
      _ = M := mul_one M

/-- The Lipschitz estimate for nearby points outside the open unit disc. -/
lemma fderiv_logLift_close (h : StreamHyp Ψ c₀ ξL) {K : ℝ≥0} (hK : LipschitzWith K (fderiv ℝ Ψ))
    {M : ℝ} (hM : ∀ w, ‖fderiv ℝ Ψ w‖ ≤ M) {z₁ z₂ : ℂ} (h1 : 1 ≤ ‖z₁‖) (h2 : 1 ≤ ‖z₂‖)
    (hd : ‖z₂ - z₁‖ ≤ 1 / 2) :
    ‖fderiv ℝ (logLift Ψ c₀) z₁ - fderiv ℝ (logLift Ψ c₀) z₂‖ ≤ (3 / 2 * K + M) * ‖z₂ - z₁‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hz1 : z₁ ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
  have hz2 : z₂ ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h2)
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = (z₂ - z₁) / z₁ := ⟨_, rfl⟩
  have hu_le : ‖u‖ ≤ ‖z₂ - z₁‖ := by
    rw [hu, norm_div]
    exact div_le_self (norm_nonneg _) h1
  have hu2 : ‖u‖ ≤ 1 / 2 := hu_le.trans hd
  have h1u : 1 + u ≠ 0 := by
    intro h0
    have hu1 : u = -1 := by linear_combination h0
    rw [hu1, norm_neg, norm_one] at hu2
    norm_num at hu2
  obtain ⟨w₂, hw₂⟩ : ∃ w₂ : ℂ, w₂ = Complex.log z₁ + Complex.log (1 + u) := ⟨_, rfl⟩
  have hzu : z₁ * ((z₂ - z₁) / z₁) = z₂ - z₁ := by field_simp
  have hexp : Complex.exp w₂ = z₂ := by
    rw [hw₂, Complex.exp_add, Complex.exp_log hz1, Complex.exp_log h1u, hu]
    linear_combination hzu
  rw [h.fderiv_logLift hz1 (Complex.exp_log hz1), h.fderiv_logLift hz2 hexp]
  have hsplit : (fderiv ℝ Ψ (Complex.log z₁)).comp (ContinuousLinearMap.mul ℝ ℂ z₁⁻¹)
        - (fderiv ℝ Ψ w₂).comp (ContinuousLinearMap.mul ℝ ℂ z₂⁻¹)
      = (fderiv ℝ Ψ (Complex.log z₁) - fderiv ℝ Ψ w₂).comp (ContinuousLinearMap.mul ℝ ℂ z₁⁻¹)
        + (fderiv ℝ Ψ w₂).comp (ContinuousLinearMap.mul ℝ ℂ (z₁⁻¹ - z₂⁻¹)) := by
    rw [map_sub (ContinuousLinearMap.mul ℝ ℂ) z₁⁻¹ z₂⁻¹, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub]
    abel
  have hw : ‖Complex.log z₁ - w₂‖ ≤ 3 / 2 * ‖z₂ - z₁‖ := by
    have e : Complex.log z₁ - w₂ = -Complex.log (1 + u) := by rw [hw₂]; ring
    rw [e, norm_neg]
    exact (Complex.norm_log_one_add_half_le_self hu2).trans (by linarith)
  have hinv : ‖z₁⁻¹ - z₂⁻¹‖ ≤ ‖z₂ - z₁‖ := by
    rw [inv_sub_inv hz1 hz2, norm_div, norm_mul]
    exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le h1 h2)
  have hA : ‖fderiv ℝ Ψ (Complex.log z₁) - fderiv ℝ Ψ w₂‖ ≤ K * ‖Complex.log z₁ - w₂‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hK.dist_le_mul _ _
  rw [hsplit]
  calc _ ≤ ‖(fderiv ℝ Ψ (Complex.log z₁) - fderiv ℝ Ψ w₂).comp
            (ContinuousLinearMap.mul ℝ ℂ z₁⁻¹)‖
          + ‖(fderiv ℝ Ψ w₂).comp (ContinuousLinearMap.mul ℝ ℂ (z₁⁻¹ - z₂⁻¹))‖ :=
        norm_add_le _ _
    _ ≤ ‖fderiv ℝ Ψ (Complex.log z₁) - fderiv ℝ Ψ w₂‖ * 1 + M * ‖z₁⁻¹ - z₂⁻¹‖ :=
        add_le_add
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_mul_inv_le h1) (norm_nonneg _)))
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hM _) (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _)
              (norm_nonneg _) hM0))
    _ ≤ K * (3 / 2 * ‖z₂ - z₁‖) * 1 + M * ‖z₂ - z₁‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (hA.trans (mul_le_mul_of_nonneg_left hw K.coe_nonneg))
            zero_le_one)
          (mul_le_mul_of_nonneg_left hinv hM0)
    _ = (3 / 2 * K + M) * ‖z₂ - z₁‖ := by ring

/-- The Lipschitz estimate when `‖z₁‖ ≤ ‖z₂‖`. -/
lemma fderiv_logLift_lip_aux (h : StreamHyp Ψ c₀ ξL) {K : ℝ≥0}
    (hK : LipschitzWith K (fderiv ℝ Ψ)) {M : ℝ} (hM : ∀ w, ‖fderiv ℝ Ψ w‖ ≤ M) {z₁ z₂ : ℂ}
    (h12 : ‖z₁‖ ≤ ‖z₂‖) :
    ‖fderiv ℝ (logLift Ψ c₀) z₁ - fderiv ℝ (logLift Ψ c₀) z₂‖
      ≤ (3 / 2 * K + 4 * M) * ‖z₂ - z₁‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hd0 : 0 ≤ ‖z₂ - z₁‖ := norm_nonneg _
  have hKd : 0 ≤ (K : ℝ) * ‖z₂ - z₁‖ := mul_nonneg hK0 hd0
  have hMd : 0 ≤ M * ‖z₂ - z₁‖ := mul_nonneg hM0 hd0
  rcases lt_or_ge (1 / 2) ‖z₂ - z₁‖ with hfar | hnear
  · have hb := norm_sub_le (fderiv ℝ (logLift Ψ c₀) z₁) (fderiv ℝ (logLift Ψ c₀) z₂)
    have h1 := h.norm_fderiv_logLift_le hM z₁
    have h2 := h.norm_fderiv_logLift_le hM z₂
    have : M * (1 / 2) ≤ M * ‖z₂ - z₁‖ := mul_le_mul_of_nonneg_left hfar.le hM0
    linarith
  · rcases le_or_gt ‖z₂‖ 1 with hz2 | hz2
    · rw [h.fderiv_logLift_disc hz2, h.fderiv_logLift_disc (h12.trans hz2), sub_zero, norm_zero]
      linarith
    · rcases le_or_gt 1 ‖z₁‖ with hz1 | hz1
      · have := h.fderiv_logLift_close hK hM hz1 (hz1.trans h12) hnear
        linarith
      · -- compare `z₂` with its radial projection `z'` on the unit circle
        have hpos : 0 < ‖z₂‖ := one_pos.trans hz2
        obtain ⟨z', hz'⟩ : ∃ z' : ℂ, z' = (‖z₂‖⁻¹ : ℝ) • z₂ := ⟨_, rfl⟩
        have hn' : ‖z'‖ = 1 := by
          rw [hz', norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
        have hdiff : ‖z₂ - z'‖ = ‖z₂‖ - 1 := by
          have e : z₂ - z' = (1 - ‖z₂‖⁻¹ : ℝ) • z₂ := by rw [hz', sub_smul, one_smul]
          rw [e, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hz2.le)), sub_mul, one_mul,
            inv_mul_cancel₀ hpos.ne']
        have hgap : ‖z₂‖ - ‖z₁‖ ≤ ‖z₂ - z₁‖ := norm_sub_norm_le z₂ z₁
        have hc := h.fderiv_logLift_close hK hM hn'.ge hz2.le (by rw [hdiff]; linarith)
        rw [h.fderiv_logLift_disc hn'.le, zero_sub, norm_neg, hdiff] at hc
        rw [h.fderiv_logLift_disc hz1.le, zero_sub, norm_neg]
        have : (3 / 2 * (K : ℝ) + M) * (‖z₂‖ - 1) ≤ (3 / 2 * K + M) * ‖z₂ - z₁‖ :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith

lemma lipschitz_fderiv_logLift (h : StreamHyp Ψ c₀ ξL) :
    ∃ C : ℝ≥0, LipschitzWith C (fderiv ℝ (logLift Ψ c₀)) := by
  obtain ⟨K, hK⟩ := h.lip
  obtain ⟨M, hM⟩ := h.bound
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨⟨3 / 2 * (K : ℝ) + 4 * M, by linarith [K.coe_nonneg]⟩,
    LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  show _ ≤ (3 / 2 * (K : ℝ) + 4 * M) * _
  rcases le_total ‖z₁‖ ‖z₂‖ with h12 | h12
  · exact (h.fderiv_logLift_lip_aux hK hM h12).trans_eq (by rw [norm_sub_rev z₂])
  · rw [norm_sub_rev]
    exact h.fderiv_logLift_lip_aux hK hM h12

/-- `Dψ(p) = (Dφ)(toC p) ∘ toC`, `φ` the stream as a function of `z`. -/
lemma fderiv_liftStream (p : Point) :
    fderiv ℝ (liftStream Ψ c₀) p =
      (fderiv ℝ (logLift Ψ c₀) (toC p)).comp (toC : Point →L[ℝ] ℂ) := by
  rw [liftStream_eq]
  exact toC.comp_right_fderiv

/-- A4. Differentiability of the planar stream. -/
theorem differentiable_liftStream (h : StreamHyp Ψ c₀ ξL) : Differentiable ℝ (liftStream Ψ c₀) := by
  rw [liftStream_eq]
  exact h.differentiable_logLift.comp toC.differentiable

/-- A4. The derivative formula: for `z = toC p ≠ 0` and any `w` with `exp w = z`,
`Dψ(p) = DΨ(w) ∘ (z⁻¹ ·) ∘ toC`. -/
theorem fderiv_liftStream_eq (h : StreamHyp Ψ c₀ ξL) {p : Point} {w : ℂ} (hz : toC p ≠ 0)
    (hw : Complex.exp w = toC p) :
    fderiv ℝ (liftStream Ψ c₀) p =
      ((fderiv ℝ Ψ w).comp (ContinuousLinearMap.mul ℝ ℂ (toC p)⁻¹)).comp
        (toC : Point →L[ℝ] ℂ) := by
  rw [fderiv_liftStream, h.fderiv_logLift hz hw]

/-- A4. The derivative of the planar stream is Lipschitz. -/
theorem lipschitz_fderiv_liftStream (h : StreamHyp Ψ c₀ ξL) :
    ∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ (liftStream Ψ c₀)) := by
  obtain ⟨C, hC⟩ := h.lipschitz_fderiv_logLift
  have e : fderiv ℝ (liftStream Ψ c₀) = fun p =>
      (fderiv ℝ (logLift Ψ c₀) ((toC : Point →L[ℝ] ℂ) p)).comp (toC : Point →L[ℝ] ℂ) :=
    funext fun p => fderiv_liftStream p
  rw [e]
  exact ⟨_, lipschitzWith_comp_right _ hC⟩

/-- A4. The derivative vanishes on the closed unit disc. -/
theorem fderiv_liftStream_disc (h : StreamHyp Ψ c₀ ξL) {p : Point} (hp : radius p ≤ 1) :
    fderiv ℝ (liftStream Ψ c₀) p = 0 := by
  rw [fderiv_liftStream, h.fderiv_logLift_disc (by rw [norm_toC]; exact hp),
    ContinuousLinearMap.zero_comp]

/-- A4. The derivative vanishes on `radius ≥ exp ξL`. -/
theorem fderiv_liftStream_far (h : StreamHyp Ψ c₀ ξL) {p : Point} (hp : Real.exp ξL ≤ radius p) :
    fderiv ℝ (liftStream Ψ c₀) p = 0 := by
  rw [fderiv_liftStream, h.fderiv_logLift_far (by rw [norm_toC]; exact hp),
    ContinuousLinearMap.zero_comp]

lemma liftStream_zero (Ψ : ℂ → ℂ) (c₀ : ℂ) : liftStream Ψ c₀ 0 = c₀ := by
  show (if toC 0 = 0 then c₀ else Ψ (Complex.log (toC 0))) = c₀
  rw [if_pos (map_zero toC)]

lemma liftStream_eq_of_exp (h : StreamHyp Ψ c₀ ξL) {p : Point} {w : ℂ} (hz : toC p ≠ 0)
    (hw : Complex.exp w = toC p) : liftStream Ψ c₀ p = Ψ w := by
  show (if toC p = 0 then c₀ else Ψ (Complex.log (toC p))) = Ψ w
  rw [if_neg hz]
  exact h.eq_of_exp hz hw

/-- The curl of the planar stream is a Lipschitz trial field. -/
theorem curlOf_liftStream_lipSol (h : StreamHyp Ψ c₀ ξL) (c : ℂ) :
    VK.LipSol (curlOf c (liftStream Ψ c₀)) := by
  obtain ⟨K, hK⟩ := h.lipschitz_fderiv_liftStream
  exact curlOf_lipSol c h.differentiable_liftStream hK (fun p hp => h.fderiv_liftStream_disc hp)
    (fun p hp => h.fderiv_liftStream_far hp)

end StreamHyp

/-! ## A5: the trial field of a log-polar stream -/

/-- A5. The velocity field `2^{-1/2} ∇^⊥ψ` of a `StreamHyp` stream, as a trial field. -/
def streamField (Ψ : ℂ → ℂ) (c₀ : ℂ) (ξL : ℝ) (h : StreamHyp Ψ c₀ ξL) (κ : ℝ) : VK.TestSol κ :=
  VK.TestSol.mk κ (curlOf (Real.sqrt 2 : ℂ)⁻¹ (liftStream Ψ c₀)) (h.curlOf_liftStream_lipSol _)

@[simp] lemma streamField_val (Ψ : ℂ → ℂ) (c₀ : ℂ) (ξL : ℝ) (h : StreamHyp Ψ c₀ ξL) (κ : ℝ) :
    (streamField Ψ c₀ ξL h κ).val = curlOf (Real.sqrt 2 : ℂ)⁻¹ (liftStream Ψ c₀) := rfl

lemma clmC_eq_zero_of_axes {L : Point →L[ℝ] ℂ} (h0 : L (axis 0) = 0) (h1 : L (axis 1) = 0) :
    L = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • axis 0 + v.2 • axis 1 := by
    ext <;> simp [axis]
  rw [hv, map_add, map_smul, map_smul, h0, h1]
  simp

/-- A nonconstant differentiable stream has a nonzero curl. -/
lemma curlOf_ne_zero {c : ℂ} (hc : c ≠ 0) {ψ : Point → ℂ} (hd : Differentiable ℝ ψ)
    {p q : Point} (hpq : ψ p ≠ ψ q) : curlOf c ψ ≠ 0 := by
  intro h0
  apply hpq
  refine is_const_of_fderiv_eq_zero hd (fun x => ?_) p q
  have e0 := congrFun (congrFun h0 x) 0
  have e1 := congrFun (congrFun h0 x) 1
  simp [curlOf, hc] at e0 e1
  exact clmC_eq_zero_of_axes e1 e0

lemma sqrt_two_inv_ne_zero : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos))

/-- A5. The trial field of a nonconstant stream is nonzero. -/
theorem streamField_ne_zero {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) (κ : ℝ)
    {p q : Point} (hpq : liftStream Ψ c₀ p ≠ liftStream Ψ c₀ q) : streamField Ψ c₀ ξL h κ ≠ 0 := by
  intro h0
  have h1 := congrArg VK.TestSol.val h0
  rw [streamField_val, VK.TestSol.val_zero] at h1
  exact curlOf_ne_zero sqrt_two_inv_ne_zero h.differentiable_liftStream hpq h1

theorem toVκ_streamField_ne_zero {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
    (κ : ℝ) [Fact (0 < κ)] {p q : Point} (hpq : liftStream Ψ c₀ p ≠ liftStream Ψ c₀ q) :
    VK.toVκ κ (streamField Ψ c₀ ξL h κ) ≠ 0 := by
  intro h0
  have h1 : ‖streamField Ψ c₀ ξL h κ‖ = 0 := by rw [← VK.norm_toVκ, h0, norm_zero]
  exact streamField_ne_zero h κ hpq (norm_eq_zero.1 h1)

/-! ## Control: a concrete `StreamHyp` stream with nonzero trial field

`ctrlStream w = b(Re w)`, `b` a smooth bump on ℝ equal to 1 near 1 and 0 off `(1/2, 3/2)`:
2πi-periodic, `0` on `Re w ≤ 0` (wall value `c₀ = 0`) and on `Re w ≥ 2` (`ξL = 2`). -/

/-- The bump. -/
def ctrlBump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The bump as a complex function of one real variable. -/
def ctrlF (x : ℝ) : ℂ := (ctrlBump x : ℂ)

/-- The control stream. -/
def ctrlStream (w : ℂ) : ℂ := ctrlF w.re

lemma ctrlF_c2 : ContDiff ℝ 2 ctrlF := Complex.ofRealCLM.contDiff.comp ctrlBump.contDiff

lemma ctrlF_cpt : HasCompactSupport ctrlF :=
  ctrlBump.hasCompactSupport.comp_left Complex.ofReal_zero

lemma fderiv_ctrlStream (w : ℂ) :
    fderiv ℝ ctrlStream w = (fderiv ℝ ctrlF (Complex.reCLM w)).comp Complex.reCLM :=
  (((ctrlF_c2.differentiable (by simp)) _).hasFDerivAt.comp w
    Complex.reCLM.hasFDerivAt).fderiv

lemma ctrlBump_zero {x : ℝ} (hx : x ≤ 0 ∨ 2 ≤ x) : ctrlBump x = 0 := by
  apply ctrlBump.zero_of_le_dist
  show (1 / 2 : ℝ) ≤ dist x 1
  rw [Real.dist_eq]
  rcases hx with hx | hx
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

theorem ctrl_streamHyp : StreamHyp ctrlStream 0 2 where
  diff := (ctrlF_c2.differentiable (by simp)).comp Complex.reCLM.differentiable
  lip := by
    obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (ctrlF_cpt.fderiv ℝ)
      (ctrlF_c2.fderiv_right (m := 1) (by norm_num)) (by simp)
    have e : fderiv ℝ ctrlStream = fun w =>
        (fderiv ℝ ctrlF (Complex.reCLM w)).comp Complex.reCLM := funext fderiv_ctrlStream
    rw [e]
    exact ⟨_, lipschitzWith_comp_right Complex.reCLM hC⟩
  bound := by
    obtain ⟨B, hB⟩ := (ctrlF_cpt.fderiv ℝ).exists_bound_of_continuous
      (ctrlF_c2.continuous_fderiv (by simp))
    refine ⟨B * ‖(Complex.reCLM : ℂ →L[ℝ] ℝ)‖, fun w => ?_⟩
    rw [fderiv_ctrlStream]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  periodic := fun w => by simp [ctrlStream]
  wall := fun w hw => by simp [ctrlStream, ctrlF, ctrlBump_zero (Or.inl hw)]
  far := fun w hw => by simp [ctrlStream, ctrlF, ctrlBump_zero (Or.inr hw)]

/-- Control: the trial field of `ctrlStream` is nonzero (its planar stream is `0` at the
origin and `1` at `e₁ · e`). -/
theorem ctrl_streamField_ne_zero (κ : ℝ) : streamField ctrlStream 0 2 ctrl_streamHyp κ ≠ 0 := by
  have hz : toC (toC.symm (Complex.exp 1)) ≠ 0 := by
    rw [toC.apply_symm_apply]
    exact Complex.exp_ne_zero 1
  have hval : liftStream ctrlStream 0 (toC.symm (Complex.exp 1)) = 1 := by
    rw [ctrl_streamHyp.liftStream_eq_of_exp hz (by rw [toC.apply_symm_apply])]
    simp only [ctrlStream, ctrlF, Complex.one_re]
    rw [ctrlBump.one_of_mem_closedBall (Metric.mem_closedBall_self ctrlBump.rIn_pos.le)]
    simp
  refine streamField_ne_zero ctrl_streamHyp κ (p := 0) (q := toC.symm (Complex.exp 1)) ?_
  rw [StreamHyp.liftStream_zero, hval]
  exact zero_ne_one

end Karman.Wake

#print axioms Karman.Wake.curlOf_lipSol
#print axioms Karman.Wake.StreamHyp.differentiable_liftStream
#print axioms Karman.Wake.StreamHyp.fderiv_liftStream_eq
#print axioms Karman.Wake.StreamHyp.lipschitz_fderiv_liftStream
#print axioms Karman.Wake.StreamHyp.fderiv_liftStream_disc
#print axioms Karman.Wake.StreamHyp.fderiv_liftStream_far
#print axioms Karman.Wake.streamField
#print axioms Karman.Wake.streamField_ne_zero
#print axioms Karman.Wake.toVκ_streamField_ne_zero
#print axioms Karman.Wake.ctrl_streamHyp
#print axioms Karman.Wake.ctrl_streamField_ne_zero
