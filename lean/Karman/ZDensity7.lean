import Karman.ZDensity5
import Karman.ZDensity6
import Karman.JetEmbed

/-!
# Z-density, step 6: assembly. Z-jets are H¹ limits of test fields

`h1Approx_of_first_order`: v ∈ L², ∇v ∈ L², ∇v an L²-limit of test gradients, `Trace v 0` ⇒ `VK.H1Approx v`.
`h1Approx_of_Z`: `Z v → VK.H1Approx v`.

Given ε: R with small L² tails of v and ∇v beyond R (`tendsto_tail`); a test φ from `weighted_approx` with
‖∇v − ∇φ‖₂ small and ‖v − φ‖ small on r < 2R + 1; c from `poincare_Acl` for the stream s of φ; ψ = `cutField φ R c`.
Pointwise, with χ = χ_R, A = {R ≤ r ≤ 2R}:
‖v − ψ‖ ≤ 1_{r<2R+1}‖v − φ‖ + 1_{r≥R}‖v‖ + (K₁/R)1_A|s − c|,
‖∂ⱼv − ∂ⱼψ‖ ≤ ‖∂ⱼv − ∂ⱼφ‖ + 1_{r≥R}‖∂ⱼv‖ + (2K₁/R)1_A‖φ‖ + (K₂/R²)1_A|s − c|,
and ‖s − c‖_{L²(A)} ≤ 12R‖φ‖_{L²(A)} ≤ 12R(‖v − φ‖_{L²(r<2R+1)} + ‖v‖_{L²(r≥R)}).
-/

noncomputable section
namespace Karman.Wake.ZDens
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal

/-- The exterior {r ≥ R}. -/
def ext (R : ℝ) : Set Point := {x | R ≤ radius x}

lemma measurableSet_ext (R : ℝ) : MeasurableSet (ext R) := measurable_radius measurableSet_Ici

/-- L² tails vanish. -/
lemma tendsto_tail {E : Type} [NormedAddCommGroup E] {f : Point → E} (hf : MemLp f 2 dx) :
    Tendsto (fun n : ℕ => eLpNorm f 2 (dx.restrict (ext n))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => eLpNorm f 2 (dx.restrict (ext n)) ^ 2) atTop (𝓝 0) := by
    simp_rw [eLpNorm_two_sq, ← lintegral_indicator (measurableSet_ext _)]
    have hfin : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂dx ≠ ⊤ := by
      rw [← eLpNorm_two_sq]; exact ENNReal.pow_ne_top hf.2.ne
    have := tendsto_lintegral_of_dominated_convergence' (μ := dx)
      (F := fun n : ℕ => (ext n).indicator fun x => ‖f x‖ₑ ^ 2) (f := fun _ => 0)
      (fun x => ‖f x‖ₑ ^ 2)
      (fun n => (hf.1.enorm.pow_const 2).indicator (measurableSet_ext _))
      (fun n => ae_of_all _ fun x => indicator_le_self _ _ x) hfin
      (ae_of_all _ fun x => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop ⌈radius x⌉₊] with n hn
        have : x ∉ ext n := fun h => by
          have h1 : (n : ℝ) ≤ radius x := h
          have h2 : radius x ≤ ⌈radius x⌉₊ := Nat.le_ceil _
          have h3 : (⌈radius x⌉₊ : ℝ) < n := by exact_mod_cast hn
          linarith
        rw [indicator_of_notMem this]))
    simpa using this
  have hc := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
  have := hc.comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma restrict_Acl_eq {R : ℝ} (hR : 1 < R) : dx.restrict (Acl R) = volume.restrict (Acl R) := by
  rw [dx, Measure.restrict_restrict (measurableSet_Acl R)]
  congr 1
  refine inter_eq_left.2 fun x hx => ?_
  show 1 < radius x
  exact lt_of_lt_of_le hR hx.1

/-- Poincaré for the stream of a test field, in eLpNorm form. -/
lemma eLpNorm_stream_le {φ : Field ℂ} (hφ : Test φ) {R : ℝ} (hR : 1 < R) :
    ∃ c : ℂ, eLpNorm (fun x => stream φ x - c) 2 (dx.restrict (Acl R)) ≤
      ENNReal.ofReal (12 * R) * eLpNorm φ 2 (dx.restrict (Acl R)) := by
  have hs1 : ContDiff ℝ 1 (stream φ) := by
    exact_mod_cast contDiff_infty.mp (contDiff_stream hφ.1 (sol_of_test hφ)) 1
  have hφ1 : ContDiff ℝ 1 φ := by exact_mod_cast contDiff_infty.mp hφ.1 1
  obtain ⟨c, hc⟩ := poincare_Acl hs1 (by linarith : (0 : ℝ) < R)
  refine ⟨c, ?_⟩
  rw [restrict_Acl_eq hR, ← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq,
    eLpNorm_two_sq]
  refine hc.trans ?_
  have hpt : ∀ x, ‖partialD 0 (stream φ) x‖ₑ ^ 2 + ‖partialD 1 (stream φ) x‖ₑ ^ 2 ≤ 2 * ‖φ x‖ₑ ^ 2 :=
    fun x => by
      rw [stream_partial0 hφ1 (sol_of_test hφ) x, stream_partial1 hφ1 (sol_of_test hφ) x, enorm_neg, two_mul]
      exact add_le_add (ENNReal.pow_le_pow_left (enorm_comp_le _ _))
        (ENNReal.pow_le_pow_left (enorm_comp_le _ _))
  calc ENNReal.ofReal (66 * R ^ 2) * ∫⁻ x in Acl R, (‖partialD 0 (stream φ) x‖ₑ ^ 2 +
        ‖partialD 1 (stream φ) x‖ₑ ^ 2)
      ≤ ENNReal.ofReal (66 * R ^ 2) * ∫⁻ x in Acl R, 2 * ‖φ x‖ₑ ^ 2 := by
        gcongr with x; exact hpt x
    _ = ENNReal.ofReal (66 * R ^ 2) * 2 * ∫⁻ x in Acl R, ‖φ x‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (by norm_num), mul_assoc]
    _ ≤ ENNReal.ofReal (12 * R) ^ 2 * ∫⁻ x in Acl R, ‖φ x‖ₑ ^ 2 := by
        gcongr
        rw [← ENNReal.ofReal_pow (by linarith), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ## Pointwise bounds for the cutoff -/

lemma norm_partialD_stream_le {φ : Field ℂ} (hφ : Test φ) (j : Idx) (x : Point) :
    ‖partialD j (stream φ) x‖ ≤ ‖φ x‖ := by
  have hφ1 : ContDiff ℝ 1 φ := by exact_mod_cast contDiff_infty.mp hφ.1 1
  fin_cases j
  · simp only [Fin.zero_eta]
    rw [stream_partial0 hφ1 (sol_of_test hφ) x, norm_neg]; exact norm_le_pi_norm _ _
  · simp only [Fin.mk_one]
    rw [stream_partial1 hφ1 (sol_of_test hφ) x]; exact norm_le_pi_norm _ _

lemma abs_perp_le {R K : ℝ} (hR : 0 < R) (hK : ∀ i x, |partialD i chi1 x| ≤ K) (k : Idx) (x : Point) :
    |perp R k x| ≤ K / R := by
  rw [perp, abs_mul, abs_sgn, one_mul]; exact pd1_chiR_bound hR hK _ x

lemma abs_partialD_perp_le {R K : ℝ} (hR : 0 < R) (hK : ∀ i j x, |partialD j (partialD i chi1) x| ≤ K)
    (k j : Idx) (x : Point) : |partialD j (perp R k) x| ≤ K / R ^ 2 := by
  rw [partialD_perp, abs_mul, abs_sgn, one_mul]; exact pd2_chiR_bound hR hK _ _ x

lemma not_Acl {R : ℝ} {x : Point} (hx : x ∉ Acl R) : radius x < R ∨ 2 * R < radius x := by
  by_contra h
  push Not at h
  exact hx ⟨h.1, h.2⟩

lemma mul_le_of_mem01 {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hbc : b ≤ c) :
    a * b ≤ c := by nlinarith

/-- Pointwise bound for `v − ψ`. -/
lemma pw_u (v : Jet ℂ) {φ : Field ℂ} {R K₁ : ℝ} (hR : 1 < R) (hK : ∀ i x, |partialD i chi1 x| ≤ K₁)
    (c : ℂ) (x : Point) :
    ‖(v.u - cutField φ R c) x‖ ≤ (rdisc (2 * R + 1)).indicator (fun x => ‖(v.u - φ) x‖) x +
      (ext R).indicator (fun x => ‖v.u x‖) x +
      (Acl R).indicator (fun x => K₁ / R * ‖stream φ x - c‖) x := by
  have hR0 : 0 < R := by linarith
  have hK0 : 0 ≤ K₁ := (abs_nonneg _).trans (hK 0 0)
  have t1 : ∀ k, |chiR R x| * ‖v.u x k - φ x k‖ ≤ (rdisc (2 * R + 1)).indicator (fun x => ‖(v.u - φ) x‖) x := by
    intro k
    by_cases hx : x ∈ rdisc (2 * R + 1)
    · rw [indicator_of_mem hx, abs_of_nonneg (chiR_mem x).1]
      exact mul_le_of_mem01 (chiR_mem x).1 (chiR_mem x).2 (norm_nonneg _)
        (norm_le_pi_norm ((v.u - φ) x) k)
    · have : 2 * R ≤ radius x := by
        have : 2 * R + 1 ≤ radius x := not_lt.1 hx
        linarith
      rw [indicator_of_notMem hx, chiR_eq_zero hR0 this]; simp
  have t2 : ∀ k, |1 - chiR R x| * ‖v.u x k‖ ≤ (ext R).indicator (fun x => ‖v.u x‖) x := by
    intro k
    by_cases hx : x ∈ ext R
    · rw [indicator_of_mem hx, abs_of_nonneg (by linarith [(chiR_mem (R := R) x).2])]
      exact mul_le_of_mem01 (by linarith [(chiR_mem (R := R) x).2]) (by linarith [(chiR_mem (R := R) x).1])
        (norm_nonneg _) (norm_le_pi_norm (v.u x) k)
    · have : radius x ≤ R := le_of_lt (not_le.1 hx)
      rw [indicator_of_notMem hx, chiR_eq_one hR0 this]; simp
  have t3 : ∀ k, |perp R k x| * ‖stream φ x - c‖ ≤
      (Acl R).indicator (fun x => K₁ / R * ‖stream φ x - c‖) x := by
    intro k
    by_cases hx : x ∈ Acl R
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (abs_perp_le hR0 hK k x) (norm_nonneg _)
    · rw [indicator_of_notMem hx, perp_zero hR0 (not_Acl hx)]; simp
  have hnn : 0 ≤ (rdisc (2 * R + 1)).indicator (fun x => ‖(v.u - φ) x‖) x +
      (ext R).indicator (fun x => ‖v.u x‖) x +
      (Acl R).indicator (fun x => K₁ / R * ‖stream φ x - c‖) x :=
    add_nonneg (add_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)
      (indicator_nonneg (fun _ _ => norm_nonneg _) _))
      (indicator_nonneg (fun _ _ => mul_nonneg (div_nonneg hK0 hR0.le) (norm_nonneg _)) _)
  refine (pi_norm_le_iff_of_nonneg hnn).2 fun k => ?_
  have e : (v.u - cutField φ R c) x k = ((chiR R x : ℝ) : ℂ) * (v.u x k - φ x k) +
      ((1 - chiR R x : ℝ) : ℂ) * v.u x k - ((perp R k x : ℝ) : ℂ) * (stream φ x - c) := by
    simp only [Pi.sub_apply, cutField, Complex.real_smul]; push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (add_le_add (t1 k) (t2 k)) (t3 k)

/-- Pointwise bound for `∂ⱼv − ∂ⱼψ`. -/
lemma pw_d (v : Jet ℂ) {φ : Field ℂ} (hφ : Test φ) {R K₁ K₂ : ℝ} (hR : 1 < R)
    (hK₁ : ∀ i x, |partialD i chi1 x| ≤ K₁) (hK₂ : ∀ i j x, |partialD j (partialD i chi1) x| ≤ K₂)
    (c : ℂ) (j : Idx) (x : Point) :
    ‖(v.d j - partialD j (cutField φ R c)) x‖ ≤ ‖(v.d j - partialD j φ) x‖ +
      (ext R).indicator (fun x => ‖v.d j x‖) x +
      (Acl R).indicator (fun x => 2 * K₁ / R * ‖φ x‖) x +
        (Acl R).indicator (fun x => K₂ / R ^ 2 * ‖stream φ x - c‖) x := by
  have hR0 : 0 < R := by linarith
  have hK0 : 0 ≤ K₁ := (abs_nonneg _).trans (hK₁ 0 0)
  have hK0' : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ 0 0 0)
  have hnn : 0 ≤ ‖(v.d j - partialD j φ) x‖ + (ext R).indicator (fun x => ‖v.d j x‖) x +
      (Acl R).indicator (fun x => 2 * K₁ / R * ‖φ x‖) x +
        (Acl R).indicator (fun x => K₂ / R ^ 2 * ‖stream φ x - c‖) x :=
    add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => norm_nonneg _) _))
      (indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (norm_nonneg _)) _))
      (indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (norm_nonneg _)) _)
  refine (pi_norm_le_iff_of_nonneg hnn).2 fun k => ?_
  have e : (v.d j - partialD j (cutField φ R c)) x k =
      ((chiR R x : ℝ) : ℂ) * (v.d j x k - partialD j φ x k) + ((1 - chiR R x : ℝ) : ℂ) * v.d j x k -
      (((partialD j (chiR R) x : ℝ) : ℂ) * φ x k + ((perp R k x : ℝ) : ℂ) * partialD j (stream φ) x) -
      ((partialD j (perp R k) x : ℝ) : ℂ) * (stream φ x - c) := by
    simp only [Pi.sub_apply, partialD_cutField hφ R c j k x, Complex.real_smul]; push_cast; ring
  rw [e]
  have t1 : |chiR R x| * ‖v.d j x k - partialD j φ x k‖ ≤ ‖(v.d j - partialD j φ) x‖ := by
    rw [abs_of_nonneg (chiR_mem x).1]
    exact mul_le_of_mem01 (chiR_mem x).1 (chiR_mem x).2 (norm_nonneg _)
      (norm_le_pi_norm ((v.d j - partialD j φ) x) k)
  have t2 : |1 - chiR R x| * ‖v.d j x k‖ ≤ (ext R).indicator (fun x => ‖v.d j x‖) x := by
    by_cases hx : x ∈ ext R
    · rw [indicator_of_mem hx, abs_of_nonneg (by linarith [(chiR_mem (R := R) x).2])]
      exact mul_le_of_mem01 (by linarith [(chiR_mem (R := R) x).2]) (by linarith [(chiR_mem (R := R) x).1])
        (norm_nonneg _) (norm_le_pi_norm (v.d j x) k)
    · have : radius x ≤ R := le_of_lt (not_le.1 hx)
      rw [indicator_of_notMem hx, chiR_eq_one hR0 this]; simp
  have t3 : |partialD j (chiR R) x| * ‖φ x k‖ + |perp R k x| * ‖partialD j (stream φ) x‖ ≤
      (Acl R).indicator (fun x => 2 * K₁ / R * ‖φ x‖) x := by
    by_cases hx : x ∈ Acl R
    · rw [indicator_of_mem hx]
      have a1 := mul_le_mul (pd1_chiR_bound hR0 hK₁ j x) (norm_le_pi_norm (φ x) k) (norm_nonneg _)
        (by positivity)
      have a2 := mul_le_mul (abs_perp_le hR0 hK₁ k x) (norm_partialD_stream_le hφ j x) (norm_nonneg _)
        (by positivity)
      calc _ ≤ K₁ / R * ‖φ x‖ + K₁ / R * ‖φ x‖ := add_le_add a1 a2
        _ = 2 * K₁ / R * ‖φ x‖ := by ring
    · rw [indicator_of_notMem hx, pd1_chiR_zero hR0 (not_Acl hx), perp_zero hR0 (not_Acl hx)]; simp
  have t4 : |partialD j (perp R k) x| * ‖stream φ x - c‖ ≤
      (Acl R).indicator (fun x => K₂ / R ^ 2 * ‖stream φ x - c‖) x := by
    by_cases hx : x ∈ Acl R
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (abs_partialD_perp_le hR0 hK₂ k j x) (norm_nonneg _)
    · rw [indicator_of_notMem hx, partialD_perp, pd2_chiR_zero hR0 (not_Acl hx)]; simp
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) (norm_add_le _ _)) le_rfl).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith [t1, t2, t3, t4]

end Karman.Wake.ZDens
