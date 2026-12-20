import Karman.EnvStrip
import Karman.BaseBoundStrip
import Karman.Statement
import Karman.BaseTame2
import Karman.SeamBall

/-! # The base stream near a point of the spline region (envelope lane, region 1)

For x with x₂ > 0, 1 < |x| and log |x| < bx 167, `baseStream LC` agrees near x with y ↦ y₂ + `Pin` (log |y|, θ(y)),
θ(y) = arccos(y₁/|y|): the blend weight `rise (bx 167) (bx 174)` vanishes for ξ ≤ bx 167, so `Base.matched` is
`Base.interior` there. This is the germ identity the polar entries of `EnvPolar` are applied to.
-/

noncomputable section
namespace Karman.Wake.EnvStrip
open Real Filter Topology

/-- The polar point (log r, θ) of y, θ = arccos(y₁/r) ∈ [0, π]. -/
def polarPt (y : Point) : ℝ × ℝ := (Real.log (radius y), Real.arccos (y.1 / radius y))

lemma continuousAt_radius (x : Point) : ContinuousAt radius x := by
  unfold radius; fun_prop

/-- **The germ of the base stream in the spline region.** -/
theorem baseStream_eventuallyEq {x : Point} (hx2 : 0 < x.2) (hr : 1 < radius x)
    (hb : Real.log (radius x) < Base.bx 167) :
    baseStream LC =ᶠ[𝓝 x] fun y => y.2 + Pin (polarPt y) := by
  have h1 : ∀ᶠ y in 𝓝 x, 0 < y.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds hx2)
  have h2 : ∀ᶠ y in 𝓝 x, 1 < radius y :=
    (continuousAt_radius x).eventually (lt_mem_nhds hr)
  have hlog : ContinuousAt (fun y => Real.log (radius y)) x :=
    (continuousAt_radius x).log (by linarith)
  have h3 : ∀ᶠ y in 𝓝 x, Real.log (radius y) < Base.bx 167 :=
    hlog.eventually (gt_mem_nhds hb)
  filter_upwards [h1, h2, h3] with y hy2 hyr hyb
  have hn : ¬ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ≤ 1 := by
    have : radius y = Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := rfl
    rw [← this]; linarith
  have hneg : ¬ y.2 < 0 := by linarith
  have hχ : Base.rise (Base.bx 167) (Base.bx 174) (Real.log (radius y)) = 0 := Base.rise_low hyb.le
  simp only [baseStream, hn, hneg, if_false, Base.matched]
  change y.2 + ((1 - Base.rise (Base.bx 167) (Base.bx 174) (Real.log (radius y))) *
      Base.interior LC (Real.log (radius y)) (Real.arccos (y.1 / radius y)) +
    Base.rise (Base.bx 167) (Base.bx 174) (Real.log (radius y)) *
      Base.exterior LC (Real.log (radius y)) (Real.arccos (y.1 / radius y))) = _
  rw [hχ]
  simp [Pin, polarPt]

/-- **The base stream is odd across the axis** off the axis: θ = arccos(y₁/r) does not see the sign of y₂. -/
theorem baseStream_reflect (l : ℝ) {y : Point} (hy : y.2 ≠ 0) :
    baseStream l (y.1, -y.2) = -baseStream l y := by
  have hsq : (-y.2) ^ 2 = y.2 ^ 2 := by ring
  unfold baseStream
  simp only [hsq]
  split_ifs with h1 h2 h3 <;> first | (exfalso; rcases lt_or_gt_of_ne hy with h | h <;> linarith) | ring

/-- **C² of the spline off finitely many lines** (from `Base.interior_tame2`): the guard of
`EnvelopeStripCertified` holds at every point of the open strip off finitely many ξ-lines and θ-lines. -/
theorem pin_contDiffAt_off : ∃ K T : Finset ℝ, ∀ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → q.2 < π → q.1 ∉ K → q.2 ∉ T →
    ContDiffAt ℝ 2 Pin q := by
  obtain ⟨K, T, C, -, h⟩ := Base.interior_tame2 0 LC
  exact ⟨K, T, fun q h1 h2 h3 hK hT => (h q ⟨h1, h2, h3⟩ hK hT).1⟩

lemma cos_polarPt {u : Point} (hr : 0 < radius u) : Real.cos (polarPt u).2 = u.1 / radius u := by
  have hr2 : radius u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : |u.1 / radius u| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact Real.abs_le_sqrt (by nlinarith)
  exact Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2

lemma sin_polarPt {u : Point} (hr : 0 < radius u) (hu2 : 0 < u.2) :
    Real.sin (polarPt u).2 = u.2 / radius u := by
  have hr2 : radius u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by positivity)
  show Real.sin (Real.arccos (u.1 / radius u)) = _
  rw [Real.sin_arccos]
  have : 1 - (u.1 / radius u) ^ 2 = (u.2 / radius u) ^ 2 := by
    field_simp; linarith
  rw [this, Real.sqrt_sq (div_pos hu2 hr).le]

/-- **A good Cartesian point is a good polar point**: off the circles r ∈ exp K and the lines at the angles of T,
a point of the upper half-plane outside the unit disc has polar point in the open strip off the lines ξ ∈ K, θ ∈ T. -/
theorem polar_good {K T : Finset ℝ} {u : Point} (hu2 : 0 < u.2) (hr : 1 < radius u)
    (hK : Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ K.image Real.exp) (hT : ∀ b ∈ T, Seam.lineF b u ≠ 0) :
    0 < (polarPt u).1 ∧ 0 < (polarPt u).2 ∧ (polarPt u).2 < π ∧ (polarPt u).1 ∉ K ∧ (polarPt u).2 ∉ T := by
  have hr0 : 0 < radius u := by linarith
  have hr2 : radius u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : u.1 / radius u < 1 := by
    rw [div_lt_one hr0]
    have : u.1 ^ 2 < radius u ^ 2 := by nlinarith
    nlinarith [abs_lt_of_sq_lt_sq' this hr0.le]
  have hgt : -1 < u.1 / radius u := by
    rw [lt_div_iff₀ hr0]
    have : u.1 ^ 2 < radius u ^ 2 := by nlinarith
    nlinarith [abs_lt_of_sq_lt_sq' this hr0.le]
  refine ⟨Real.log_pos hr, Real.arccos_pos.2 hlt, Real.arccos_lt_pi.2 hgt, fun hm => hK ?_, fun hm => ?_⟩
  · exact Finset.mem_image.2 ⟨_, hm, Real.exp_log hr0⟩
  · apply hT _ hm
    show u.1 * Real.sin (polarPt u).2 - u.2 * Real.cos (polarPt u).2 = 0
    rw [sin_polarPt hr0 hu2, cos_polarPt hr0]
    ring

end Karman.Wake.EnvStrip

#print axioms Karman.Wake.EnvStrip.baseStream_eventuallyEq
#print axioms Karman.Wake.EnvStrip.pin_contDiffAt_off
#print axioms Karman.Wake.EnvStrip.baseStream_reflect
#print axioms Karman.Wake.EnvStrip.polar_good
