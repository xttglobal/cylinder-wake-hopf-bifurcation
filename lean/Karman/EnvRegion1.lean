import Karman.EnvPolar
import Karman.EnvColumn
import Karman.EnvLocal

/-! # Region 1 of the envelope: glue (in progress)

`EnvStrip.polarW` (the program's polar entries, written with `d1`, `d2`) is EnvPolar's `ent1 … ent5` for p = `Pin`
at a C² point (`polarW_eq_ent`).
-/

noncomputable section
namespace Karman.Wake.EnvStrip
open Real Filter Topology EnvPolar

lemma d2_eq {q v w : ℝ × ℝ} (hC : ContDiffAt ℝ 2 Pin q) : d2 q v w = fderiv ℝ (fderiv ℝ Pin) q w v := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ Pin) q := hC.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ Pin) q := h1.differentiableAt (by norm_num)
  unfold d2
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- **The program's polar entries are EnvPolar's entries** for p = `Pin`. -/
theorem polarW_eq_ent {x : ℝ × ℝ} (hx : 0 < x.2) (hC : ContDiffAt ℝ 2 Pin (q₀ x)) :
    polarW (q₀ x).1 (q₀ x).2 0 = ent1 Pin x ∧ polarW (q₀ x).1 (q₀ x).2 1 = ent2 Pin x ∧
    polarW (q₀ x).1 (q₀ x).2 2 = ent3 Pin x ∧ polarW (q₀ x).1 (q₀ x).2 3 = ent4 Pin x ∧
    polarW (q₀ x).1 (q₀ x).2 4 = ent5 Pin x := by
  have hq : ((q₀ x).1, (q₀ x).2) = q₀ x := rfl
  have hs : fderiv ℝ (fderiv ℝ Pin) (q₀ x) (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ Pin) (q₀ x) (1, 0) (0, 1) :=
    hC.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _
  simp only [polarW, hq, d1, d2_eq hC, hs, cos_q₀ x hx, sin_q₀ x hx]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ent1, ent2, ent3, ent4, ent5, eA, eD, eE, pX, pT, pXX, pXT, pTT]

/-- The sup-norm operator norm of a map ℝ² → (Idx → ℝ) is at most its largest row sum. -/
lemma opNorm_le_rows (M : Point →L[ℝ] (Idx → ℝ)) {C : ℝ}
    (h0 : |M (axis 0) 0| + |M (axis 1) 0| ≤ C) (h1 : |M (axis 0) 1| + |M (axis 1) 1| ≤ C) : ‖M‖ ≤ C := by
  have hC : 0 ≤ C := le_trans (by positivity) h0
  refine M.opNorm_le_bound hC fun z => ?_
  have hz : z = z.1 • axis 0 + z.2 • axis 1 := by ext <;> simp [axis]
  have h1z : |z.1| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le z
  have h2z : |z.2| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le z
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have hMz : M z = z.1 • M (axis 0) + z.2 • M (axis 1) := by
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  rw [hMz, Real.norm_eq_abs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hk : |M (axis 0) k| + |M (axis 1) k| ≤ C := by fin_cases k <;> assumption
  calc |z.1 * M (axis 0) k + z.2 * M (axis 1) k| ≤ |z.1| * |M (axis 0) k| + |z.2| * |M (axis 1) k| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖z‖ * |M (axis 0) k| + ‖z‖ * |M (axis 1) k| := by gcongr
    _ = ‖z‖ * (|M (axis 0) k| + |M (axis 1) k|) := by ring
    _ ≤ ‖z‖ * C := by gcongr
    _ = C * ‖z‖ := mul_comm _ _

/-- **Region 1, upper half-plane: the good-point bounds.** At a point u with u₂ > 0, 16000 ≤ r, bx 111 ≤ log r <
bx 167 where `Pin` is C² at its polar point: ‖DU(u)‖ ≤ 4.5·10⁻⁴ (sup norms) and |U(u)|² ≤ 1.1.
`hb174 : bx 167 ≤ bx 174` is a knot fact (FarAssembly `fa_bx167`, `fa_bx174`). -/
theorem good_upper (hS : EnvelopeStripCertified) (hW : Karman.BaseC.FluxWords) (hb174 : Base.bx 167 ≤ Base.bx 174)
    {u : Point} (hu2 : 0 < u.2) (hr : 16000 ≤ radius u) (h111 : Base.bx 111 ≤ Real.log (radius u))
    (hb : Real.log (radius u) < Base.bx 167) (hC : ContDiffAt ℝ 2 Pin (q₀ u)) :
    ‖fderiv ℝ (centreField LC) u‖ ≤ 0.00045 ∧ centreField LC u 0 ^ 2 + centreField LC u 1 ^ 2 ≤ 1.1 := by
  have hr0 : 0 < radius u := by linarith
  have hΨ : ∀ᶠ y in 𝓝 u, baseStream LC y = y.2 + Pin (q₀ y) :=
    baseStream_eventuallyEq hu2 (by linarith) hb
  have hexp : Real.exp (q₀ u).1 = radius u := Real.exp_log hr0
  have hθ0 : 0 ≤ (q₀ u).2 := Real.arccos_nonneg _
  have hθπ : (q₀ u).2 ≤ π := Real.arccos_le_pi _
  have hξ : Real.log 16000 ≤ (q₀ u).1 := Real.log_le_log (by norm_num) hr
  obtain ⟨b0, b1, b3, b24⟩ := polar_bounds hS hW hξ h111 (le_trans hb.le hb174) hθ0 hθπ hC
  obtain ⟨e1, e2, e3, e4, e5⟩ := polarW_eq_ent hu2 hC
  rw [hexp, e1] at b0; rw [hexp, e2] at b1; rw [hexp, e4] at b3; rw [hexp, e3, e5] at b24
  have b2 : |ent3 Pin u| ≤ 0.000022 * radius u ^ 2 :=
    le_trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (ent5 Pin u)])) b24
  have b5 : |ent5 Pin u| ≤ 0.000022 * radius u ^ 2 :=
    le_trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (ent3 Pin u)])) b24
  obtain ⟨p0, p1, p2, p3⟩ := field_partials (Ψ := baseStream LC) hu2 hC hΨ
  obtain ⟨-, -, hsq⟩ := field_sq (Ψ := baseStream LC) hu2 hC hΨ
  rw [EnvPolar.centreField_eq]
  simp only [partialD] at p0 p1 p2 p3
  have hr2 : 0 < radius u ^ 2 := by positivity
  have q : ∀ (a e : ℝ), radius u ^ 2 * a = e → |a| = |e| / radius u ^ 2 := fun a e h => by
    rw [← h, abs_mul, abs_of_pos hr2]; field_simp
  refine ⟨opNorm_le_rows _ ?_ ?_, ?_⟩
  · rw [q _ _ p0, q _ _ p1, ← add_div, div_le_iff₀ hr2]; linarith
  · rw [q _ _ p2, q _ _ p3, abs_neg, ← add_div, div_le_iff₀ hr2]; linarith
  · rw [hsq]
    have a1 : |ent1 Pin u / radius u| ≤ 0.0157 := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; linarith
    have a2 : |ent2 Pin u / radius u| ≤ 0.0079 := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; linarith
    have c1 := abs_le.1 a1
    have c2 : (ent2 Pin u / radius u) ^ 2 ≤ 0.0079 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
    nlinarith [c1.1, c1.2]

/-- The germ of the base stream in the spline region, lower half-plane. -/
lemma baseStream_lower_germ {u : Point} (hu2 : u.2 < 0) (hr : 1 < radius u)
    (hb : Real.log (radius u) < Base.bx 167) : ∀ᶠ y in 𝓝 u, baseStream LC y = y.2 - Pin (q₀ y) := by
  have hlog : ContinuousAt (fun y => Real.log (radius y)) u :=
    (continuousAt_radius u).log (by linarith)
  filter_upwards [baseStream_near_lower LC hr hu2, hlog.eventually (gt_mem_nhds hb)] with y h hy
  rw [h]
  have hχ : Base.rise (Base.bx 167) (Base.bx 174) (q₀ y).1 = 0 := Base.rise_low hy.le
  simp only [Base.matched, hχ, Pin]
  ring

/-- **Region 1, lower half-plane: the good-point bounds** (by the reflection R). -/
theorem good_lower (hS : EnvelopeStripCertified) (hW : Karman.BaseC.FluxWords) (hb174 : Base.bx 167 ≤ Base.bx 174)
    {u : Point} (hu2 : u.2 < 0) (hr : 16000 ≤ radius u) (h111 : Base.bx 111 ≤ Real.log (radius u))
    (hb : Real.log (radius u) < Base.bx 167) (hC : ContDiffAt ℝ 2 Pin (q₀ u)) :
    ‖fderiv ℝ (centreField LC) u‖ ≤ 0.00045 ∧ centreField LC u 0 ^ 2 + centreField LC u 1 ^ 2 ≤ 1.1 := by
  have hr0 : 0 < radius u := by linarith
  have hΨ := baseStream_lower_germ hu2 (by linarith) hb
  have hRu : 0 < (R u).2 := by simp; linarith
  have hqR : q₀ (R u) = q₀ u := q₀_R u
  have hCR : ContDiffAt ℝ 2 Pin (q₀ (R u)) := by rw [hqR]; exact hC
  have hexp : Real.exp (q₀ (R u)).1 = radius u := by rw [hqR]; exact Real.exp_log hr0
  have hθ0 : 0 ≤ (q₀ (R u)).2 := Real.arccos_nonneg _
  have hθπ : (q₀ (R u)).2 ≤ π := Real.arccos_le_pi _
  have hξ : Real.log 16000 ≤ (q₀ (R u)).1 := by rw [hqR]; exact Real.log_le_log (by norm_num) hr
  have h111' : Base.bx 111 ≤ (q₀ (R u)).1 := by rw [hqR]; exact h111
  have h174' : (q₀ (R u)).1 ≤ Base.bx 174 := by rw [hqR]; exact le_trans hb.le hb174
  obtain ⟨b0, b1, b3, b24⟩ := polar_bounds hS hW hξ h111' h174' hθ0 hθπ hCR
  obtain ⟨e1, e2, e3, e4, e5⟩ := polarW_eq_ent hRu hCR
  rw [hexp, e1] at b0; rw [hexp, e2] at b1; rw [hexp, e4] at b3; rw [hexp, e3, e5] at b24
  have b2 : |ent3 Pin (R u)| ≤ 0.000022 * radius u ^ 2 :=
    le_trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (ent5 Pin (R u))])) b24
  have b5 : |ent5 Pin (R u)| ≤ 0.000022 * radius u ^ 2 :=
    le_trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (ent3 Pin (R u))])) b24
  obtain ⟨p0, p1, p2, p3⟩ := field_partials_lower (Ψ := baseStream LC) hu2 hC hΨ
  obtain ⟨-, -, hsq⟩ := field_sq_lower (Ψ := baseStream LC) hu2 hC hΨ
  rw [EnvPolar.centreField_eq]
  simp only [partialD] at p0 p1 p2 p3
  have hr2 : 0 < radius u ^ 2 := by positivity
  have q : ∀ (a e : ℝ), radius u ^ 2 * a = e → |a| = |e| / radius u ^ 2 := fun a e h => by
    rw [← h, abs_mul, abs_of_pos hr2]; field_simp
  refine ⟨opNorm_le_rows _ ?_ ?_, ?_⟩
  · rw [q _ _ p0, q _ _ p1, abs_neg, ← add_div, div_le_iff₀ hr2]; linarith
  · rw [q _ _ p2, q _ _ p3, abs_neg, abs_neg, ← add_div, div_le_iff₀ hr2]; linarith
  · rw [hsq]
    have a1 : |ent1 Pin (R u) / radius u| ≤ 0.0157 := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; linarith
    have a2 : |ent2 Pin (R u) / radius u| ≤ 0.0079 := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; linarith
    have c1 := abs_le.1 a1
    have c2 : (ent2 Pin (R u) / radius u) ^ 2 ≤ 0.0079 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
    nlinarith [c1.1, c1.2]

/-- **C² at the good points**: there are finite R, A such that every u outside the unit disc off the circles of radius
in R and the lines `lineF b u = 0`, b ∈ A, is off the axis and `Pin` is C² at its polar point. -/
theorem good_contDiff : ∃ R A : Finset ℝ, ∀ u : Point, 1 < radius u → Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R →
    (∀ b ∈ A, Seam.lineF b u ≠ 0) → u.2 ≠ 0 ∧ ContDiffAt ℝ 2 Pin (q₀ u) := by
  obtain ⟨K, T, hKT⟩ := pin_contDiffAt_off
  refine ⟨K.image Real.exp, insert 0 (T ∪ T.image Neg.neg), fun u hr hR hA => ?_⟩
  have h2 : u.2 ≠ 0 := by
    intro h0; apply hA 0 (Finset.mem_insert_self _ _); simp [Seam.lineF, h0]
  refine ⟨h2, ?_⟩
  rcases lt_or_gt_of_ne h2 with hneg | hpos
  · -- lower half: the reflected point
    have hRu : 0 < (R u).2 := by simp; linarith
    have hrR : 1 < radius (R u) := by rw [radius_R]; exact hr
    have hRR : Real.sqrt ((R u).1 ^ 2 + (R u).2 ^ 2) ∉ K.image Real.exp := by
      simpa [R_apply, neg_sq] using hR
    have hTR : ∀ b ∈ T, Seam.lineF b (R u) ≠ 0 := fun b hb h => by
      apply hA (-b) (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)))
      simp only [Seam.lineF, R_apply] at h ⊢
      rw [Real.sin_neg, Real.cos_neg]; linarith
    obtain ⟨a1, a2, a3, a4, a5⟩ := polar_good (K := K) (T := T) hRu hrR hRR hTR
    have := hKT _ a1 a2 a3 a4 a5
    rwa [show polarPt (R u) = q₀ u from q₀_R u] at this
  · have hTu : ∀ b ∈ T, Seam.lineF b u ≠ 0 := fun b hb =>
      hA b (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb))
    obtain ⟨a1, a2, a3, a4, a5⟩ := polar_good (K := K) (T := T) hpos hr hR hTu
    exact hKT _ a1 a2 a3 a4 a5

lemma q₀_contDiffAt {u : Point} (hu : u.2 ≠ 0) : ContDiffAt ℝ 2 q₀ u := by
  have hpos : 0 < u.1 ^ 2 + u.2 ^ 2 := by positivity
  have hr : 0 < radius u := Real.sqrt_pos.2 hpos
  have hrad : ContDiffAt ℝ 2 radius u :=
    ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hpos.ne'
  have hlog : ContDiffAt ℝ 2 (fun y => Real.log (radius y)) u := hrad.log hr.ne'
  have hq : ContDiffAt ℝ 2 (fun y : Point => y.1 / radius y) u := contDiffAt_fst.div hrad hr.ne'
  have hr2 : radius u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt hpos.le
  have hlt : u.1 ^ 2 < radius u ^ 2 := by
    have : 0 < u.2 ^ 2 := by positivity
    linarith
  have habs : |u.1| < radius u := abs_lt_of_sq_lt_sq' hlt hr.le |> fun h => abs_lt.2 h
  have h1 : u.1 / radius u ≠ -1 := by
    intro h; rw [div_eq_iff hr.ne'] at h; linarith [(abs_lt.1 habs).1]
  have h2 : u.1 / radius u ≠ 1 := by
    intro h; rw [div_eq_iff hr.ne'] at h; linarith [(abs_lt.1 habs).2]
  have ha : ContDiffAt ℝ 2 Real.arccos (u.1 / radius u) := Real.contDiffAt_arccos h1 h2
  have harc : ContDiffAt ℝ 2 (fun y : Point => Real.arccos (y.1 / radius y)) u :=
    ContDiffAt.comp (g := Real.arccos) (f := fun y : Point => y.1 / radius y) u ha hq
  exact hlog.prodMk harc

/-- **The base velocity is differentiable at the good points of the spline region.** -/
theorem centreField_diff {u : Point} (hu : u.2 ≠ 0) (hr : 1 < radius u) (hb : Real.log (radius u) < Base.bx 167)
    (hC : ContDiffAt ℝ 2 Pin (q₀ u)) : DifferentiableAt ℝ (centreField LC) u := by
  have hP : ContDiffAt ℝ 2 (fun y => Pin (q₀ y)) u := hC.comp u (q₀_contDiffAt hu)
  obtain ⟨F, hF, hg⟩ : ∃ F : Point → ℝ, ContDiffAt ℝ 2 F u ∧ baseStream LC =ᶠ[𝓝 u] F := by
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · exact ⟨_, contDiffAt_snd.sub hP, baseStream_lower_germ hneg hr hb⟩
    · exact ⟨_, contDiffAt_snd.add hP, baseStream_eventuallyEq hpos hr hb⟩
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) u :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdΨ : DifferentiableAt ℝ (fderiv ℝ (baseStream LC)) u :=
    hdF.congr_of_eventuallyEq hg.fderiv
  rw [EnvPolar.centreField_eq]
  refine differentiableAt_pi.2 fun k => ?_
  fin_cases k
  · show DifferentiableAt ℝ (fun y => field (baseStream LC) y 0) u
    unfold field pert
    exact (differentiableAt_const _).add ((hdΨ.clm_apply (differentiableAt_const _)).sub_const _)
  · show DifferentiableAt ℝ (fun y => field (baseStream LC) y 1) u
    unfold field pert
    simp only [show (1 : Idx) ≠ 0 by decide, if_false]
    exact (differentiableAt_const _).add (hdΨ.clm_apply (differentiableAt_const _)).neg

section knots
open Base

lemma bx111_eq : bx 111 = 4135057460583487 / 2 ^ 49 := by
  have h : KnotLit.radial.getD 111 (0, 0) = (4135057460583487, 49) := by decide +kernel
  unfold bx; rw [if_pos (by norm_num), h]; simp only [dval]; norm_num

lemma bx167_eq : bx 167 = 6811101942426797 / 2 ^ 49 := by
  have h : KnotLit.radial.getD 167 (0, 0) = (6811101942426797, 49) := by decide +kernel
  unfold bx; rw [if_pos (by norm_num), h]; simp only [dval]; norm_num

lemma bx174_eq : bx 174 = 7107984177886919 / 2 ^ 49 := by
  have h : KnotLit.radial.getD 174 (0, 0) = (7107984177886919, 49) := by decide +kernel
  unfold bx; rw [if_pos (by norm_num), h]; simp only [dval]; norm_num

/-- Knot fact: bx 167 ≤ bx 174. -/
lemma bx167_le_bx174 : bx 167 ≤ bx 174 := by rw [bx167_eq, bx174_eq]; norm_num

/-- Knot fact: bx 111 (≈ 7.3453) ≤ log 16000 (≥ 8). -/
lemma bx111_le_log : bx 111 ≤ Real.log 16000 := by
  have h8 : (8 : ℝ) ≤ Real.log 16000 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    calc Real.exp 1 ^ 8 ≤ 2.7182818286 ^ 8 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 8
      _ ≤ 16000 := by norm_num
  rw [bx111_eq]; linarith [show (4135057460583487 / 2 ^ 49 : ℝ) ≤ 8 by norm_num]

end knots

end Karman.Wake.EnvStrip

#print axioms Karman.Wake.EnvStrip.polarW_eq_ent
#print axioms Karman.Wake.EnvStrip.opNorm_le_rows
#print axioms Karman.Wake.EnvStrip.good_upper
#print axioms Karman.Wake.EnvStrip.good_lower
#print axioms Karman.Wake.EnvStrip.bx111_le_log
#print axioms Karman.Wake.EnvStrip.good_contDiff
#print axioms Karman.Wake.EnvStrip.centreField_diff
#print axioms Karman.Wake.EnvStrip.bx167_le_bx174
