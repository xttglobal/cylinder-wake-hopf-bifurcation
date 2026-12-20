import Karman.ZDensity2
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Z-density, steps 2–3 concluded: tests approximate a Z-jet in L²(Ω, w dx) with gradients in L²(Ω)

`ae_eq_of_weighted_limit`: a weighted-L² limit g of tests φₙ whose gradients converge to ∇v in L², for a jet v
with `Trace v 0`, equals v a.e. `weighted_approx`: the conclusion of steps 1–3.
-/

noncomputable section
namespace Karman.Wake.ZDens
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal

instance : IsLocallyFiniteMeasure dx := by unfold dx; infer_instance

lemma test_ctest {φ : Field ℂ} (h : Test φ) : CTest φ := ⟨h.1, h.2.1, h.2.2.1⟩

lemma ctest_sub {φ ψ : Field ℂ} (hφ : CTest φ) (hψ : CTest ψ) : CTest (φ - ψ) :=
  ⟨hφ.1.sub hψ.1, hφ.2.1.sub hψ.2.1, (tsupport_sub φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

lemma partialD_sub {φ ψ : Field ℂ} (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ) (i : Idx) :
    partialD i (φ - ψ) = partialD i φ - partialD i ψ := by
  funext x
  unfold partialD
  rw [fderiv_sub (hφ x) (hψ x)]
  rfl

lemma continuous_partialD_ctest {φ : Field ℂ} (hφ : CTest φ) (i : Idx) : Continuous (partialD i φ) :=
  (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const

lemma memLp_partialD_ctest {φ : Field ℂ} (hφ : CTest φ) (i : Idx) : MemLp (partialD i φ) 2 dx := by
  have hs : HasCompactSupport (partialD i φ) :=
    (hφ.2.1.fderiv (𝕜 := ℝ)).mono fun x hx h => hx (by simp [partialD, h])
  exact ((continuous_partialD_ctest hφ i).memLp_of_hasCompactSupport (μ := volume) hs).restrict Ω

lemma memLp_ctest_μw {φ : Field ℂ} (hφ : CTest φ) : MemLp φ 2 μw :=
  ⟨hφ.1.continuous.aestronglyMeasurable, lt_of_le_of_lt (hardy_ctest_eLpNorm hφ)
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2
      ⟨(memLp_partialD_ctest hφ 0).2, (memLp_partialD_ctest hφ 1).2⟩))⟩

/-- Zero extension of a dx-locally integrable function is locally integrable on the plane. -/
lemma locallyIntegrable_indicator_Ω {F : Point → ℂ} (hF : LocallyIntegrable F dx) :
    LocallyIntegrable (Ω.indicator F) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have h := (hF.integrableOn_isCompact hK : IntegrableOn F K dx)
  show Integrable (Ω.indicator F) (volume.restrict K)
  rw [integrable_indicator_iff measurableSet_Ω]
  show Integrable F ((volume.restrict K).restrict Ω)
  rw [Measure.restrict_comm measurableSet_Ω]
  exact h

lemma not_mem_Ω_of_norm {x : Point} (hx : ‖x‖ < 1 / 2) : x ∉ Ω := by
  intro h
  have h1 : (1 : ℝ) < radius x := h
  have a1 : |x.1| < 1 / 2 := by
    have := (norm_fst_le x).trans_lt hx; rwa [Real.norm_eq_abs] at this
  have a2 : |x.2| < 1 / 2 := by
    have := (norm_snd_le x).trans_lt hx; rwa [Real.norm_eq_abs] at this
  have hr : radius x ≤ 1 := by
    unfold radius
    rw [Real.sqrt_le_one]
    nlinarith [abs_nonneg x.1, abs_nonneg x.2, sq_abs x.1, sq_abs x.2]
  linarith

/-- **Identification of the weighted limit.** -/
theorem ae_eq_of_weighted_limit {v : Jet ℂ} (htr : Trace v 0) (hdm : ∀ i, AEStronglyMeasurable (v.d i) dx)
    {g : Field ℂ} (hg : MemLp g 2 μw) {φ : ℕ → Field ℂ} (hφ : ∀ n, CTest (φ n))
    (h1 : Tendsto (fun n => eLpNorm (φ n - g) 2 μw) atTop (𝓝 0))
    (h2 : ∀ i, Tendsto (fun n => eLpNorm (v.d i - partialD i (φ n)) 2 dx) atTop (𝓝 0)) :
    g =ᵐ[dx] v.u := by
  have hk : ∀ k : Idx, ∀ᵐ x ∂dx, g x k = v.u x k := by
    intro k
    set U : Point → ℂ := Ω.indicator (fun x => g x k - v.u x k) with hUdef
    have hvli : LocallyIntegrable (fun x => v.u x k) dx := by
      have := locallyIntegrableOn_univ.1 (htr 0 k).1
      simpa only [Pi.zero_apply, sub_zero] using this
    have hdli : ∀ i, LocallyIntegrable (fun x => v.d i x k) dx := fun i =>
      locallyIntegrableOn_univ.1 (htr i k).2.1
    have hgli := locallyIntegrable_of_memLp_μw hg k
    have hU : LocallyIntegrable U volume := locallyIntegrable_indicator_Ω (hgli.sub hvli)
    have hW : ∀ (i : Idx) (η : Point → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ y, partialD i η y • U y = 0 := by
      intro i η hη hcη
      have eJ : (∫ y, partialD i η y • U y) = ∫ y, partialD i η y • (g y k - v.u y k) ∂dx := by
        have : (fun y => partialD i η y • U y) =
            Ω.indicator (fun y => partialD i η y • (g y k - v.u y k)) :=
          funext fun y => (indicator_smul_apply Ω (partialD i η) _ y).symm
        rw [this, integral_indicator measurableSet_Ω]; rfl
      rw [eJ]
      set J := ∫ y, partialD i η y • (g y k - v.u y k) ∂dx with hJ
      have hηc : Continuous (partialD i η) := (hη.continuous_fderiv (by simp)).clm_apply continuous_const
      have hηs : HasCompactSupport (partialD i η) := hcη.fderiv_apply (𝕜 := ℝ) (axis i)
      obtain ⟨M₁, hM₁⟩ := hηc.bounded_above_of_compact_support hηs
      obtain ⟨M₀, hM₀⟩ := hη.continuous.bounded_above_of_compact_support hcη
      obtain ⟨R, hR, hRs⟩ := exists_rdisc hcη.isCompact
      have hout : ∀ x, R ≤ radius x → x ∉ tsupport η := fun x hx hs => not_lt.2 hx (hRs hs)
      have hz1 : ∀ x, R ≤ radius x → partialD i η x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hout x hx (tsupport_fderiv_apply_subset ℝ (axis i) h)
      have hz0 : ∀ x, R ≤ radius x → η x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hout x hx)
      set C₁ := ENNReal.ofReal (R * (1 + Real.log R)) * dx (rdisc R) ^ (1 / 2 : ℝ)
      set C₂ := dx (rdisc R) ^ (1 / 2 : ℝ)
      have hgm : AEStronglyMeasurable g dx := hg.1.mono_ac dx_ac_μw
      have bound : ∀ n, ‖J‖ₑ ≤ ENNReal.ofReal M₁ * (C₁ * eLpNorm (φ n - g) 2 μw) +
          ENNReal.ofReal M₀ * (C₂ * eLpNorm (v.d i - partialD i (φ n)) 2 dx) := by
        intro n
        have hφn := hφ n
        have hφc : Continuous fun x => φ n x k := (continuous_apply k).comp hφn.1.continuous
        have hφd : Continuous fun x => partialD i (φ n) x k :=
          (continuous_apply k).comp (continuous_partialD_ctest hφn i)
        have A1 : Integrable (fun x => partialD i η x • g x k) dx := integrable_smul_of_li hgli hηc hηs
        have A2 : Integrable (fun x => partialD i η x • φ n x k) dx :=
          integrable_smul_of_li hφc.locallyIntegrable hηc hηs
        have A3 : Integrable (fun x => partialD i η x • v.u x k) dx := integrable_smul_of_li hvli hηc hηs
        have B1 : Integrable (fun x => η x • v.d i x k) dx :=
          integrable_smul_of_li (hdli i) hη.continuous hcη
        have B2 : Integrable (fun x => η x • partialD i (φ n) x k) dx :=
          integrable_smul_of_li hφd.locallyIntegrable hη.continuous hcη
        have ibp := ibp_ctest hφn hη hcη i k
        have tr := (htr i k).2.2 η hη hcη (subset_univ _)
        simp only [Pi.zero_apply, sub_zero] at tr
        have eJ' : J = (∫ x, partialD i η x • (g - φ n) x k ∂dx) +
            ∫ x, η x • (v.d i - partialD i (φ n)) x k ∂dx := by
          have a : J = (∫ x, partialD i η x • g x k ∂dx) - ∫ x, partialD i η x • v.u x k ∂dx := by
            rw [hJ, ← integral_sub A1 A3]; simp only [smul_sub]
          have b : (∫ x, partialD i η x • (g - φ n) x k ∂dx) =
              (∫ x, partialD i η x • g x k ∂dx) - ∫ x, partialD i η x • φ n x k ∂dx := by
            rw [← integral_sub A1 A2]; simp only [Pi.sub_apply, smul_sub]
          have c : (∫ x, η x • (v.d i - partialD i (φ n)) x k ∂dx) =
              (∫ x, η x • v.d i x k ∂dx) - ∫ x, η x • partialD i (φ n) x k ∂dx := by
            rw [← integral_sub B1 B2]; simp only [Pi.sub_apply, smul_sub]
          rw [a, b, c, ibp, tr]; ring
        rw [eJ']
        refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (enorm_integral_le_lintegral_enorm _).trans ?_
          refine (lintegral_pair_le (fun x => by rw [← Real.norm_eq_abs]; exact hM₁ x) hz1 _ k).trans ?_
          gcongr
          rw [← eLpNorm_sub_comm]
          exact lintegral_rdisc_le_μw hR (hgm.sub hφn.1.continuous.aestronglyMeasurable)
        · refine (enorm_integral_le_lintegral_enorm _).trans ?_
          refine (lintegral_pair_le (fun x => by rw [← Real.norm_eq_abs]; exact hM₀ x) hz0 _ k).trans ?_
          gcongr
          exact lintegral_rdisc_le_dx R ((hdm i).sub (continuous_partialD_ctest hφn i).aestronglyMeasurable)
      have hC₁ : C₁ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rpow_half_ne_top (dx_rdisc_lt_top R))
      have hC₂ : C₂ ≠ ⊤ := rpow_half_ne_top (dx_rdisc_lt_top R)
      have hlim : Tendsto (fun n => ENNReal.ofReal M₁ * (C₁ * eLpNorm (φ n - g) 2 μw) +
          ENNReal.ofReal M₀ * (C₂ * eLpNorm (v.d i - partialD i (φ n)) 2 dx)) atTop (𝓝 0) := by
        have t1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h1 (Or.inr hC₁))
          (Or.inr (ENNReal.ofReal_ne_top (r := M₁)))
        have t2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (h2 i) (Or.inr hC₂))
          (Or.inr (ENNReal.ofReal_ne_top (r := M₀)))
        simpa using t1.add t2
      have h0 : ‖J‖ₑ ≤ 0 := ge_of_tendsto' hlim bound
      exact enorm_eq_zero.1 (le_antisymm h0 bot_le)
    obtain ⟨c, hc⟩ := ae_const_of_weak_grad_zero hU hW
    have hc0 : c = 0 := by
      have hpos : volume (Metric.ball (0 : Point) (1 / 2)) ≠ 0 :=
        (Metric.measure_ball_pos volume (0 : Point) (by norm_num)).ne'
      obtain ⟨x, hx, hUx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae hc)
      have hxΩ : x ∉ Ω := not_mem_Ω_of_norm (by simpa [Metric.mem_ball, dist_zero_right] using hx)
      rw [hUdef, indicator_of_notMem hxΩ] at hUx
      exact hUx.symm
    have : ∀ᵐ x ∂volume, x ∈ Ω → g x k = v.u x k := by
      filter_upwards [hc] with x hx hxΩ
      rw [hc0, hUdef, indicator_of_mem hxΩ] at hx
      exact sub_eq_zero.1 hx
    exact (ae_restrict_iff' measurableSet_Ω).2 this
  filter_upwards [hk 0, hk 1] with x h0 h1
  funext k
  fin_cases k
  · exact h0
  · exact h1

/-- **Steps 1–3.** For a jet with ∇v ∈ L², ∇v an L²-limit of test gradients and `Trace v 0`, tests approximate v
in L²(Ω, w dx) while their gradients approximate ∇v in L²(Ω). -/
theorem weighted_approx {v : Jet ℂ} (hd : ∀ i, MemLp (v.d i) 2 dx)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ φ : Field ℂ, Test φ ∧ ∀ i, lpNorm (v.d i - partialD i φ) 2 dx < ε)
    (htr : Trace v 0) :
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ φ : Field ℂ, Test φ ∧ (∀ i, eLpNorm (v.d i - partialD i φ) 2 dx < δ) ∧
      eLpNorm (v.u - φ) 2 μw < δ := by
  have happE : ∀ δ : ℝ≥0∞, 0 < δ → ∃ φ : Field ℂ, Test φ ∧
      ∀ i, eLpNorm (v.d i - partialD i φ) 2 dx < δ := by
    intro δ hδ
    obtain ⟨r, _, hr, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    have hr0 : 0 < r := ENNReal.ofReal_pos.1 hr
    obtain ⟨φ, hφ, hφi⟩ := happ r hr0
    refine ⟨φ, hφ, fun i => ?_⟩
    rw [← ofReal_lpNorm ((hd i).sub (memLp_partialD_ctest (test_ctest hφ) i))]
    exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr0).2 (hφi i)) hrδ
  have hq : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.2 ENNReal.ofNat_ne_top
  choose φ hφ using fun n : ℕ => happE ((2 : ℝ≥0∞)⁻¹ ^ n) (ENNReal.pow_pos hq n)
  have hφc : ∀ n, CTest (φ n) := fun n => test_ctest (hφ n).1
  have hφd : ∀ n, Differentiable ℝ (φ n) := fun n => (hφc n).1.differentiable (by simp)
  have hle1 : (2 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 one_le_two
  have hpow : ∀ N n : ℕ, N ≤ n → (2 : ℝ≥0∞)⁻¹ ^ n ≤ 2⁻¹ ^ N := fun N n h =>
    pow_le_pow_of_le_one bot_le hle1 h
  have hgrad : ∀ n m (i : Idx), eLpNorm (partialD i (φ n - φ m)) 2 dx <
      (2 : ℝ≥0∞)⁻¹ ^ m + 2⁻¹ ^ n := by
    intro n m i
    have e : partialD i (φ n - φ m) =
        (v.d i - partialD i (φ m)) - (v.d i - partialD i (φ n)) := by
      rw [partialD_sub (hφd n) (hφd m)]; abel
    rw [e]
    refine lt_of_le_of_lt (eLpNorm_sub_le ((hd i).1.sub (memLp_partialD_ctest (hφc m) i).1)
      ((hd i).1.sub (memLp_partialD_ctest (hφc n) i).1) (by norm_num)) ?_
    exact ENNReal.add_lt_add ((hφ m).2 i) ((hφ n).2 i)
  have hcau : ∀ N n m : ℕ, N ≤ n → N ≤ m → eLpNorm (φ n - φ m) 2 μw < 12 * (2 : ℝ≥0∞)⁻¹ ^ N := by
    intro N n m hn hm
    refine lt_of_le_of_lt (hardy_ctest_eLpNorm (ctest_sub (hφc n) (hφc m))) ?_
    have hfin : (2 : ℝ≥0∞)⁻¹ ^ m + 2⁻¹ ^ n + (2⁻¹ ^ m + 2⁻¹ ^ n) ≠ ⊤ := by
      simp [ENNReal.add_eq_top, ENNReal.pow_eq_top_iff]
    calc 3 * (eLpNorm (partialD 0 (φ n - φ m)) 2 dx + eLpNorm (partialD 1 (φ n - φ m)) 2 dx)
        < 3 * ((2⁻¹ ^ m + 2⁻¹ ^ n) + (2⁻¹ ^ m + 2⁻¹ ^ n)) :=
          ENNReal.mul_lt_mul_right (show (3 : ℝ≥0∞) ≠ 0 by norm_num) (show (3 : ℝ≥0∞) ≠ ⊤ by norm_num)
            (ENNReal.add_lt_add (hgrad n m 0) (hgrad n m 1))
      _ ≤ 3 * ((2⁻¹ ^ N + 2⁻¹ ^ N) + (2⁻¹ ^ N + 2⁻¹ ^ N)) := by
          have h4 := add_le_add (hpow N m hm) (hpow N n hn)
          exact mul_le_mul_left' (add_le_add h4 h4) 3
      _ = 12 * 2⁻¹ ^ N := by ring
  have hB : ∑' N : ℕ, 12 * (2 : ℝ≥0∞)⁻¹ ^ N ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top (by norm_num) (by norm_num)
  obtain ⟨g, hgm, hlim⟩ := Lp.cauchy_complete_eLpNorm (p := 2) (by norm_num)
    (fun n => memLp_ctest_μw (hφc n)) hB hcau
  have hq1 : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  have hgeo : Tendsto (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 hq1
  have hdlim : ∀ i, Tendsto (fun n => eLpNorm (v.d i - partialD i (φ n)) 2 dx) atTop (𝓝 0) :=
    fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
      (fun _ => bot_le) (fun n => ((hφ n).2 i).le)
  have hae := ae_eq_of_weighted_limit htr (fun i => (hd i).1) hgm hφc hlim hdlim
  intro δ hδ
  obtain ⟨n, hn1, hn2⟩ := ((hlim.eventually (gt_mem_nhds hδ)).and
    (hgeo.eventually (gt_mem_nhds hδ))).exists
  refine ⟨φ n, (hφ n).1, fun i => lt_trans ((hφ n).2 i) hn2, ?_⟩
  have hae' : v.u - φ n =ᵐ[μw] g - φ n := by
    filter_upwards [μw_ac_dx.ae_le hae] with x hx
    simp [hx]
  rw [eLpNorm_congr_ae hae', eLpNorm_sub_comm]
  exact hn1

#print axioms weighted_approx

end Karman.Wake.ZDens
