import Karman.SepCentreRepGM
import Karman.ConvPtMain
import Karman.BaseLipGlobal
import Karman.BaseKnotFacts
import Karman.FreqPencil

/-! # The centre operator on a stream field: the transport part

Part 2 of `notes/lean/factorisation/stream-briefs.md`, Module A. The jet-trial proof of the order-0 direct
convection identity (ConvCart, ConvCartIBP, ConvPtMain, ConvPtTrial) generalised from `trialSol A k n` at
κ = `rotKappa 1` to an arbitrary `StreamHyp` stream Ψ at any κ > 0, in both parities.

* `transFlat κ Ψ` (half strip) is the direct order-0 triple of `convTerm` with the base fields `fieldAt λ_c`
  and the coefficient `kp κ = λ_c/√κ` in place of `cc` (`transFlat_rot`: at κ = `rotKappa 1` it is
  `convP (fieldAt LC) false 0` of the stream's `lap, dξ, dθ`):
  `(0, kp(f₃ ΔΨ + f₄ Ψ_θ), −kp(f₂ ΔΨ + f₄ Ψ_ξ))`, f₂, f₃, f₄ = e^{−2ξ}(Ψb_ξ, Ψb_θ, ΔΨb) of the base stream.
* `transFull κ Ψ` (full strip): the same with the base factors `σ f₂, f₃, σ f₄` read at `(ξ, |θ|)`,
  σ = sgn θ, and the stream read at `ξ + iθ` without reflection. `evenExt_transFlat`/`oddExt_transFlat`: it is
  the even (odd) extension of `transFlat` for Ψ even (odd).
* The representative of `transportField λ_c` is the global one, `centreField λ_c` (bounded and Lipschitz on
  the whole plane, `BaseLipGlobal`); no radius restriction (`locExt`) is needed.
* `direct_full` (pointwise (P) at a.e. point), `trans_int` (integration by parts), `fl2_transFull`,
  `inner_em_trans`: ⟪em u, flatFeatureFull (transFull κ Ψ)⟫ = ⟪u, λ_c 𝒯(e₁ + C(λ_c)) v⟫ for all u ∈ V_κ,
  v = the stream field of Ψ.
-/

noncomputable section
namespace Karman.Wake
namespace SepRep
open MeasureTheory Set Filter Topology
open Karman.Wake.Stress Karman.Wake.BaseBound
open scoped ComplexConjugate Real NNReal

/-! ## 1. The transport triples -/

/-- `kp κ = λ_c/√κ`. -/
def kp (κ : ℝ) : ℂ := (LC : ℂ) / ((Real.sqrt κ : ℝ) : ℂ)

/-- The half-strip transport triple `(0, kp(f₃ ΔΨ + f₄ Ψ_θ), −kp(f₂ ΔΨ + f₄ Ψ_ξ))`. -/
def transFlat (κ : ℝ) (Ψ : ℂ → ℂ) : Flat := ![0,
  fun ξ θ => kp κ * (fieldAt LC 3 ξ θ * lapLP Ψ (pt ξ θ) + fieldAt LC 4 ξ θ * dθ Ψ (pt ξ θ)),
  fun ξ θ => -kp κ * (fieldAt LC 2 ξ θ * lapLP Ψ (pt ξ θ) + fieldAt LC 4 ξ θ * dξ Ψ (pt ξ θ))]

/-- The full-strip transport triple. -/
def transFull (κ : ℝ) (Ψ : ℂ → ℂ) : Flat := ![0,
  fun ξ θ => kp κ * (fieldAt LC 3 ξ |θ| * lapLP Ψ (pt ξ θ) +
    (sgnR θ * fieldAt LC 4 ξ |θ|) * dθ Ψ (pt ξ θ)),
  fun ξ θ => -kp κ * ((sgnR θ * fieldAt LC 2 ξ |θ|) * lapLP Ψ (pt ξ θ) +
    (sgnR θ * fieldAt LC 4 ξ |θ|) * dξ Ψ (pt ξ θ))]

theorem evenExt_transFlat {Ψ : ℂ → ℂ} (he : ∀ w, Ψ (conj w) = Ψ w) (κ : ℝ) :
    flatEvenExt (transFlat κ Ψ) = transFull κ Ψ := by
  have hl : ∀ w, lapLP Ψ (conj w) = 1 * lapLP Ψ w := fun w => by rw [lapLP_conj he, one_mul]
  have hx : ∀ w, dξ Ψ (conj w) = 1 * dξ Ψ w := fun w => by rw [dξ_conj he, one_mul]
  have ht : ∀ w, dθ Ψ (conj w) = (-1) * dθ Ψ w := fun w => by rw [dθ_conj he]; ring
  funext s ξ θ
  fin_cases s
  · rfl
  · show kp κ * (fieldAt LC 3 ξ |θ| * lapLP Ψ (pt ξ |θ|) + fieldAt LC 4 ξ |θ| * dθ Ψ (pt ξ |θ|)) =
      kp κ * (fieldAt LC 3 ξ |θ| * lapLP Ψ (pt ξ θ) + (sgnR θ * fieldAt LC 4 ξ |θ|) * dθ Ψ (pt ξ θ))
    rw [at_abs hl, at_abs ht, sgnR_def]
    split_ifs <;> ring
  · show sgnR θ * (-kp κ * (fieldAt LC 2 ξ |θ| * lapLP Ψ (pt ξ |θ|) +
        fieldAt LC 4 ξ |θ| * dξ Ψ (pt ξ |θ|))) =
      -kp κ * ((sgnR θ * fieldAt LC 2 ξ |θ|) * lapLP Ψ (pt ξ θ) +
        (sgnR θ * fieldAt LC 4 ξ |θ|) * dξ Ψ (pt ξ θ))
    rw [at_abs hl, at_abs hx, sgnR_def]
    split_ifs <;> ring

theorem oddExt_transFlat {Ψ : ℂ → ℂ} (ho : ∀ w, Ψ (conj w) = -Ψ w) (κ : ℝ) :
    flatOddExt (transFlat κ Ψ) = transFull κ Ψ := by
  have hl : ∀ w, lapLP Ψ (conj w) = (-1) * lapLP Ψ w := fun w => by rw [lapLP_conj_odd ho]; ring
  have hx : ∀ w, dξ Ψ (conj w) = (-1) * dξ Ψ w := fun w => by rw [dξ_conj_odd ho]; ring
  have ht : ∀ w, dθ Ψ (conj w) = 1 * dθ Ψ w := fun w => by rw [dθ_conj_odd ho, one_mul]
  funext s ξ θ
  fin_cases s
  · show sgnR θ * (0 : ℂ) = 0
    rw [mul_zero]
  · show sgnR θ * (kp κ * (fieldAt LC 3 ξ |θ| * lapLP Ψ (pt ξ |θ|) +
        fieldAt LC 4 ξ |θ| * dθ Ψ (pt ξ |θ|))) =
      kp κ * (fieldAt LC 3 ξ |θ| * lapLP Ψ (pt ξ θ) + (sgnR θ * fieldAt LC 4 ξ |θ|) * dθ Ψ (pt ξ θ))
    rw [at_abs hl, at_abs ht, sgnR_def]
    split_ifs <;> ring
  · show -kp κ * (fieldAt LC 2 ξ |θ| * lapLP Ψ (pt ξ |θ|) + fieldAt LC 4 ξ |θ| * dξ Ψ (pt ξ |θ|)) =
      -kp κ * ((sgnR θ * fieldAt LC 2 ξ |θ|) * lapLP Ψ (pt ξ θ) +
        (sgnR θ * fieldAt LC 4 ξ |θ|) * dξ Ψ (pt ξ θ))
    rw [at_abs hl, at_abs hx, sgnR_def]
    split_ifs <;> ring

lemma curlFnFull_transFull (κ : ℝ) (Ψ : ℂ → ℂ) : curlFnFull (transFull κ Ψ) = 0 := by
  funext x; simp [curlFnFull, transFull]

/-! ## 2. The global representative of the transport field -/

lemma centreField_data' : ∃ (hm : Measurable (centreField LC)) (B : ℝ) (hB : ∀ x k, |centreField LC x k| ≤ B)
    (Kb : ℝ≥0), LipschitzWith Kb (centreField LC) ∧
      (∀ᵐ x ∂dx, ∀ k, centreField LC x k = e₁ k + baseFlow LC x k) := by
  obtain ⟨hm, ⟨B, hB⟩, ⟨Kb, hKb⟩, -, hrep⟩ := centreField_props Base.radialKnotsData
    Base.angularKnotsData Base.wallKnotData Base.axisKnotData LC
  exact ⟨hm, B, hB, Kb, hKb, hrep⟩

lemma baseTransportK_eq' (κ : ℝ) [Fact (0 < κ)] {hm : Measurable (centreField LC)} {B : ℝ}
    {hB : ∀ x k, |centreField LC x k| ≤ B}
    (hrep : ∀ᵐ x ∂dx, ∀ k, centreField LC x k = e₁ k + baseFlow LC x k) :
    Freq.baseTransportK κ LC = VK.transOp κ (centreField LC) hm B hB := by
  unfold Freq.baseTransportK
  refine VK.transOp_congr_ae _ _ _ _ _ ?_
  have h2 : ∀ᵐ x ∂dx, baseField LC x = baseFlow LC x := ae_restrict_of_ae (baseField_ae_eq LC)
  filter_upwards [hrep, h2] with x hx hx2
  funext k
  simp only [transportField, hx k, hx2]

/-- The components of `centreField λ_c`, as complex functions: Lipschitz and bounded. -/
lemma centreField_lipC : ∃ (Kb Bb : ℝ≥0), (∀ i, LipschitzWith Kb (fun x => (centreField LC x i : ℂ))) ∧
    ∀ x i, ‖(centreField LC x i : ℂ)‖ ≤ Bb := by
  obtain ⟨-, B, hB, Kb, hKb, -⟩ := centreField_data'
  refine ⟨1 * Kb, B.toNNReal, fun i => ?_, fun x i => ?_⟩
  · have hi : LipschitzWith Kb (fun x => centreField LC x i) :=
      LipschitzWith.of_dist_le_mul fun x y =>
        (dist_le_pi_dist (centreField LC x) (centreField LC y) i).trans (hKb.dist_le_mul x y)
    exact Complex.isometry_ofReal.lipschitz.comp hi
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hB x i).trans (Real.le_coe_toNNReal B)

/-- A trial field is bounded and its components are Lipschitz (any κ). -/
lemma testSol_bdd_lip_k {κ : ℝ} (V : VK.TestSol κ) :
    ∃ (B KV : ℝ≥0), (∀ x j, ‖V.val x j‖ ≤ B) ∧ ∀ j, LipschitzWith KV (fun x => V.val x j) := by
  obtain ⟨K, hK⟩ := V.lip.1
  obtain ⟨C, hC⟩ := hK.continuous.bounded_above_of_compact_support V.lip.2.1
  refine ⟨C.toNNReal, K, fun x j => ?_, fun j => ?_⟩
  · calc ‖V.val x j‖ ≤ ‖V.val x‖ := norm_le_pi_norm (V.val x) j
      _ ≤ C := hC x
      _ ≤ C.toNNReal := Real.le_coe_toNNReal C
  · exact LipschitzWith.of_dist_le_mul fun x y =>
      (dist_le_pi_dist (V.val x) (V.val y) j).trans (hK.dist_le_mul x y)

/-- The products `bᵢV_j + Vᵢb_j` and `b·V` are Lipschitz, with one constant. -/
lemma lip_products_k {b : Point → Idx → ℝ} {Kb Bb : ℝ≥0}
    (hbL : ∀ i, LipschitzWith Kb (fun x => (b x i : ℂ))) (hbB : ∀ x i, ‖(b x i : ℂ)‖ ≤ Bb)
    {κ : ℝ} (V : VK.TestSol κ) :
    ∃ K : ℝ≥0, (∀ i j, LipschitzWith K (fun x => (b x i : ℂ) * V.val x j +
      V.val x i * (b x j : ℂ))) ∧ LipschitzWith K (fun x => ∑ i : Idx, (b x i : ℂ) * V.val x i) := by
  obtain ⟨B, KV, hB, hL⟩ := testSol_bdd_lip_k V
  have hm : ∀ i j, LipschitzWith (Bb * KV + B * Kb) (fun x => (b x i : ℂ) * V.val x j) :=
    fun i j => lip_mul (hbL i) (hL j) (fun x => hbB x i) (fun x => hB x j)
  have hm' : ∀ i j, LipschitzWith (Bb * KV + B * Kb) (fun x => V.val x i * (b x j : ℂ)) := fun i j => by
    have := lip_mul (hL i) (hbL j) (fun x => hB x i) (fun x => hbB x j)
    rwa [add_comm] at this
  refine ⟨(Bb * KV + B * Kb) + (Bb * KV + B * Kb), fun i j => (hm i j).add (hm' i j), ?_⟩
  have e : (fun x => ∑ i : Idx, (b x i : ℂ) * V.val x i) =
      fun x => (b x 0 : ℂ) * V.val x 0 + (b x 1 : ℂ) * V.val x 1 :=
    funext fun x => Fin.sum_univ_two _
  rw [e]
  exact (hm 0 0).add (hm 1 1)

/-! ## 3. The pointwise identity (P) on the full strip -/

/-- The points where (P) is proved: in Ω, off the axis, the base stream C², the derivative of the planar
stream differentiable. -/
abbrev goodS (Ψ : ℂ → ℂ) (c₀ : ℂ) (x : Point) : Prop :=
  x ∈ Ω ∧ x.2 ≠ 0 ∧ ContDiffAt ℝ 2 (baseStream LC) x ∧
    DifferentiableAt ℝ (fderiv ℝ (liftStream Ψ c₀)) x

theorem ae_goodS {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) : ∀ᵐ x ∂dx, goodS Ψ c₀ x := by
  obtain ⟨K, T, C, hKT⟩ := Base.matchedTame2 LC
  have hK : ∀ᵐ x ∂(volume : Measure Point), ∀ c ∈ K, radius x ≠ Real.exp c :=
    (Filter.eventually_all_finset K).2 fun c _ => by
      rw [ae_iff]; simpa using volume_radius_eq (Real.exp c)
  have hT : ∀ᵐ x ∂(volume : Measure Point), ∀ c ∈ T, polarAngle x ≠ c :=
    (Filter.eventually_all_finset T).2 fun c _ => by
      rw [ae_iff]; simpa using volume_polarAngle_eq c
  have hY : ∀ᵐ x ∂(volume : Measure Point), x.2 ≠ 0 := by
    rw [ae_iff]; simpa using volume_snd_eq_zero
  have hD := ConvPt.ae_diff_fderiv_lift h
  rw [dx]
  filter_upwards [ae_restrict_mem VK.isOpen_Ω.measurableSet, ae_restrict_of_ae hK,
    ae_restrict_of_ae hT, ae_restrict_of_ae hY, ae_restrict_of_ae hD]
    with x hx h1 h2 h4 h5
  have hr : 1 < radius x := hx
  refine ⟨hx, h4, ?_, h5⟩
  refine ConvPt.contDiffAt_baseStream LC (fun q hq h1 h2 => (hKT q hq h1 h2).1) hr h4 ?_ ?_
  · intro hc
    exact h1 _ hc (Real.exp_log (lt_trans one_pos hr)).symm
  · intro hc
    exact h2 _ hc rfl

lemma sgnR_lp (x : Point) : sgnR (Stress.lp x).im = ((ConvPt.sgnR x : ℝ) : ℂ) := by
  rw [sgnR_def]; unfold ConvPt.sgnR; split_ifs <;> simp

/-- Everything `alg_core` needs at a good point (σ = 1 form of the full strip). -/
theorem core_full {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) {x : Point}
    (hg : goodS Ψ c₀ x) :
    ∃ (B0 B1 W0 W1 : Point →L[ℝ] ℂ),
      HasFDerivAt (fun y => (centreField LC y 0 : ℂ)) B0 x ∧
      HasFDerivAt (fun y => (centreField LC y 1 : ℂ)) B1 x ∧
      HasFDerivAt (fun y => curlOf c2 (liftStream Ψ c₀) y 0) W0 x ∧
      HasFDerivAt (fun y => curlOf c2 (liftStream Ψ c₀) y 1) W1 x ∧
      let ξ := (Stress.lp x).re
      let θ := (Stress.lp x).im
      let X1 : ℂ := (x.1 : ℂ)
      let X2 : ℂ := (x.2 : ℂ)
      let A0 : ℂ := ((fderiv ℝ (baseStream LC) x (axis 0) : ℝ) : ℂ)
      let A1 : ℂ := ((fderiv ℝ (baseStream LC) x (axis 1) : ℝ) : ℂ)
      let H00 : ℂ := ((fderiv ℝ (fderiv ℝ (baseStream LC)) x (axis 0) (axis 0) : ℝ) : ℂ)
      let H01 : ℂ := ((fderiv ℝ (fderiv ℝ (baseStream LC)) x (axis 0) (axis 1) : ℝ) : ℂ)
      let H11 : ℂ := ((fderiv ℝ (fderiv ℝ (baseStream LC)) x (axis 1) (axis 1) : ℝ) : ℂ)
      let ls := liftStream Ψ c₀
      let a0 : ℂ := fderiv ℝ ls x (axis 0)
      let a1 : ℂ := fderiv ℝ ls x (axis 1)
      let K00 : ℂ := fderiv ℝ (fderiv ℝ ls) x (axis 0) (axis 0)
      let K01 : ℂ := fderiv ℝ (fderiv ℝ ls) x (axis 0) (axis 1)
      let K11 : ℂ := fderiv ℝ (fderiv ℝ ls) x (axis 1) (axis 1)
      X1 ^ 2 + X2 ^ 2 ≠ 0 ∧
      sgnR θ * fieldAt LC 2 ξ |θ| = (X1 ^ 2 + X2 ^ 2)⁻¹ * (1 * (X1 * A0 + X2 * A1)) ∧
      fieldAt LC 3 ξ |θ| = (X1 ^ 2 + X2 ^ 2)⁻¹ * (-X2 * A0 + X1 * A1) ∧
      sgnR θ * fieldAt LC 4 ξ |θ| = (X1 ^ 2 + X2 ^ 2)⁻¹ * (1 * ((X1 * X1 * H00 + X1 * X2 * H01 +
        X2 * X1 * H01 + X2 * X2 * H11) + (X2 * X2 * H00 + -X2 * X1 * H01 + X1 * -X2 * H01 +
        X1 * X1 * H11))) ∧
      dξ Ψ (pt ξ θ) = X1 * a0 + X2 * a1 ∧ dθ Ψ (pt ξ θ) = 1 * (-X2 * a0 + X1 * a1) ∧
      lapLP Ψ (pt ξ θ) = (X1 * X1 * K00 + X1 * X2 * K01 + X2 * X1 * K01 + X2 * X2 * K11) +
        (X2 * X2 * K00 + -X2 * X1 * K01 + X1 * -X2 * K01 + X1 * X1 * K11) ∧
      (centreField LC x 0 : ℂ) = A1 ∧ (centreField LC x 1 : ℂ) = -A0 ∧
      curlOf c2 (liftStream Ψ c₀) x 0 = c2 * a1 ∧ curlOf c2 (liftStream Ψ c₀) x 1 = c2 * -a0 ∧
      B0 (axis 0) = H01 ∧ B0 (axis 1) = H11 ∧ B1 (axis 0) = -H00 ∧ B1 (axis 1) = -H01 ∧
      W0 (axis 0) = c2 * K01 ∧ W0 (axis 1) = c2 * K11 ∧ W1 (axis 0) = c2 * -K00 ∧
      W1 (axis 1) = c2 * -K01 := by
  obtain ⟨hx, hy, hC, hd⟩ := hg
  obtain ⟨-, h2, hsP⟩ := ConvPt.of_contDiffAt_two hC
  have e0 : (fun y => centreField LC y 0) = fun y => fderiv ℝ (baseStream LC) y (axis 1) :=
    funext fun y => by rw [centreField_zero]; simp [axis]
  have e1 : (fun y => centreField LC y 1) = fun y => -fderiv ℝ (baseStream LC) y (axis 0) :=
    funext fun y => by rw [centreField_one]; simp [axis]
  have hb0 : HasFDerivAt (fun y => centreField LC y 0)
      ((fderiv ℝ (fderiv ℝ (baseStream LC)) x).flip (axis 1)) x := by
    rw [e0]; exact ConvPt.hasFDerivAt_fderiv_apply h2 (axis 1)
  have hb1 : HasFDerivAt (fun y => centreField LC y 1)
      (-(fderiv ℝ (fderiv ℝ (baseStream LC)) x).flip (axis 0)) x := by
    rw [e1]; exact (ConvPt.hasFDerivAt_fderiv_apply h2 (axis 0)).neg
  have vb0 : centreField LC x 0 = fderiv ℝ (baseStream LC) x (axis 1) := congrFun e0 x
  have vb1 : centreField LC x 1 = -fderiv ℝ (baseStream LC) x (axis 0) := congrFun e1 x
  obtain ⟨hv0, hv1⟩ := ConvPt.v_jets hd
  have hsL : ∀ v w, fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) x v w =
      fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) x w v :=
    second_derivative_symmetric (fun y => (h.differentiable_liftStream y).hasFDerivAt)
      hd.hasFDerivAt
  obtain ⟨fx, ft, fl⟩ := ConvPt.base_vals hx hy hC
  have hz : toC x ≠ 0 := StreamHyp.toC_ne_zero_of_mem hx
  have hef := ConvPt.ef_lp hz
  obtain ⟨j1, j2, j3⟩ := ConvPt.trial_jets h (s0 := (Stress.lp x).re) (t0 := (Stress.lp x).im)
    (by rw [hef]; exact hd)
  rw [hef] at j1 j2 j3
  have j1' : dξ Ψ (pt (Stress.lp x).re (Stress.lp x).im) = _ := j1
  have j2' : dθ Ψ (pt (Stress.lp x).re (Stress.lp x).im) = _ := j2
  have j3' : lapLP Ψ (pt (Stress.lp x).re (Stress.lp x).im) = _ := j3
  have hN : (0 : ℝ) < x.1 ^ 2 + x.2 ^ 2 := by
    rw [← ConvPt.rr]
    exact mul_pos (ConvPt.radius_pos_of_mem hx) (ConvPt.radius_pos_of_mem hx)
  have hσ := ConvPt.sgnR_pm x
  have hc0 : HasFDerivAt (fun y => ((centreField LC y 0 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ (baseStream LC)) x).flip (axis 1))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hb0
  have hc1 : HasFDerivAt (fun y => ((centreField LC y 1 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (-(fderiv ℝ (fderiv ℝ (baseStream LC)) x).flip (axis 0))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hb1
  refine ⟨_, _, _, _, hc0, hc1, hv0, hv1, ?_⟩
  dsimp only
  rw [sgnR_lp x]
  refine ⟨by exact_mod_cast hN.ne', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [ConvPt.fieldAt_two, fx, ConvPt.exp_neg_two_lp hx, ConvPt.clm_pt (fderiv ℝ (baseStream LC) x) x]
    rcases hσ with e | e <;> rw [e] <;> simp only [smul_eq_mul] <;> push_cast <;> ring
  · rw [ConvPt.fieldAt_three, ft, ConvPt.exp_neg_two_lp hx,
      ConvPt.clm_rot (fderiv ℝ (baseStream LC) x) x]
    simp only [smul_eq_mul]
    push_cast
    ring
  · rw [ConvPt.fieldAt_four, fl, ConvPt.exp_neg_two_lp hx,
      ConvPt.bil (fderiv ℝ (fderiv ℝ (baseStream LC)) x) x x,
      ConvPt.bil_rot (fderiv ℝ (fderiv ℝ (baseStream LC)) x) x, hsP (axis 1) (axis 0)]
    rcases hσ with e | e <;> rw [e] <;> simp only [smul_eq_mul] <;> push_cast <;> ring
  · rw [j1', ConvPt.clm_pt (fderiv ℝ (liftStream Ψ c₀) x) x]
    simp only [Complex.real_smul]
  · rw [j2', ConvPt.clm_rot (fderiv ℝ (liftStream Ψ c₀) x) x]
    simp only [Complex.real_smul]
    push_cast
    ring
  · rw [j3', ConvPt.bil (fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) x) x x,
      ConvPt.bil_rot (fderiv ℝ (fderiv ℝ (liftStream Ψ c₀)) x) x, hsL (axis 1) (axis 0)]
    simp only [Complex.real_smul]
    push_cast
    ring
  · rw [vb0]
  · rw [vb1, Complex.ofReal_neg]
  · simp [curlOf]
  · simp [curlOf]
  · simp
  · simp
  · simp
  · simp [hsP (axis 1) (axis 0)]
  · simp
  · simp
  · simp
  · simp [hsL (axis 1) (axis 0)]

/-- **(P) on the full strip, pointwise**, for the two components. -/
theorem direct_full (κ : ℝ) [Fact (0 < κ)] {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
    {x : Point} (hg : goodS Ψ c₀ x) :
    ((Real.sqrt κ : ℝ) : ℂ) * velFnFull (transFull κ Ψ) x 0 =
      (LC : ℂ) * ((∑ i : Idx, partialD i (fun y => (centreField LC y i : ℂ) *
          curlOf c2 (liftStream Ψ c₀) y 0 + curlOf c2 (liftStream Ψ c₀) y i *
          (centreField LC y 0 : ℂ)) x) -
        partialD 0 (fun y => ∑ i : Idx, (centreField LC y i : ℂ) *
          curlOf c2 (liftStream Ψ c₀) y i) x) ∧
    ((Real.sqrt κ : ℝ) : ℂ) * velFnFull (transFull κ Ψ) x 1 =
      (LC : ℂ) * ((∑ i : Idx, partialD i (fun y => (centreField LC y i : ℂ) *
          curlOf c2 (liftStream Ψ c₀) y 1 + curlOf c2 (liftStream Ψ c₀) y i *
          (centreField LC y 1 : ℂ)) x) -
        partialD 1 (fun y => ∑ i : Idx, (centreField LC y i : ℂ) *
          curlOf c2 (liftStream Ψ c₀) y i) x) := by
  obtain ⟨B0, B1, W0, W1, hB0, hB1, hW0, hW1, hN, hf2, hf3, hf4, hdx, hdt, hlap,
    hβ0, hβ1, hv0, hv1, hB00, hB01, hB10, hB11, hW00, hW01, hW10, hW11⟩ := core_full h hg
  have hsk : ((Real.sqrt κ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Fact.out : 0 < κ)).ne'
  have key := ConvPt.alg_core (c := c2) (LC := (LC : ℂ)) (sk := ((Real.sqrt κ : ℝ) : ℂ))
    (R := 1) (σ := 1) (hN := hN) (hR := one_ne_zero) (hσ := Or.inl rfl) (hsk := hsk)
    (hf2 := hf2) (hf3 := hf3) (hf4 := hf4) (hf5 := rfl) (hf6 := rfl)
    (hdx := hdx) (hdt := hdt) (hlap := hlap) (hβ0 := hβ0) (hβ1 := hβ1) (hv0 := hv0) (hv1 := hv1)
    (hB00 := hB00) (hB01 := hB01) (hB10 := hB10) (hB11 := hB11) (hW00 := hW00) (hW01 := hW01)
    (hW10 := hW10) (hW11 := hW11)
  have hvd0 : velFnFull (transFull κ Ψ) x 0 =
      c2 * (-(((toC x)⁻¹.im : ℝ) : ℂ) * (kp κ * (fieldAt LC 3 (Stress.lp x).re |(Stress.lp x).im| *
          lapLP Ψ (pt (Stress.lp x).re (Stress.lp x).im) + (sgnR (Stress.lp x).im *
          fieldAt LC 4 (Stress.lp x).re |(Stress.lp x).im|) * dθ Ψ (pt (Stress.lp x).re (Stress.lp x).im))) +
        (((toC x)⁻¹.re : ℝ) : ℂ) * (-kp κ * ((sgnR (Stress.lp x).im *
          fieldAt LC 2 (Stress.lp x).re |(Stress.lp x).im|) * lapLP Ψ (pt (Stress.lp x).re (Stress.lp x).im) +
          (sgnR (Stress.lp x).im * fieldAt LC 4 (Stress.lp x).re |(Stress.lp x).im|) *
          dξ Ψ (pt (Stress.lp x).re (Stress.lp x).im)))) := rfl
  have hvd1 : velFnFull (transFull κ Ψ) x 1 =
      -c2 * ((((toC x)⁻¹.re : ℝ) : ℂ) * (kp κ * (fieldAt LC 3 (Stress.lp x).re |(Stress.lp x).im| *
          lapLP Ψ (pt (Stress.lp x).re (Stress.lp x).im) + (sgnR (Stress.lp x).im *
          fieldAt LC 4 (Stress.lp x).re |(Stress.lp x).im|) * dθ Ψ (pt (Stress.lp x).re (Stress.lp x).im))) +
        (((toC x)⁻¹.im : ℝ) : ℂ) * (-kp κ * ((sgnR (Stress.lp x).im *
          fieldAt LC 2 (Stress.lp x).re |(Stress.lp x).im|) * lapLP Ψ (pt (Stress.lp x).re (Stress.lp x).im) +
          (sgnR (Stress.lp x).im * fieldAt LC 4 (Stress.lp x).re |(Stress.lp x).im|) *
          dξ Ψ (pt (Stress.lp x).re (Stress.lp x).im)))) := rfl
  rw [ConvPt.inv_re', ConvPt.inv_im', kp] at hvd0 hvd1
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_pow]
    at hvd0 hvd1
  have hHs : HasFDerivAt (fun y => ∑ i : Idx, (centreField LC y i : ℂ) * curlOf c2 (liftStream Ψ c₀) y i)
      ((centreField LC x 0 : ℂ) • W0 + curlOf c2 (liftStream Ψ c₀) x 0 • B0 +
        ((centreField LC x 1 : ℂ) • W1 + curlOf c2 (liftStream Ψ c₀) x 1 • B1)) x :=
    ((hB0.mul hW0).add (hB1.mul hW1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [Fin.sum_univ_two])
  have gh : ∀ j : Idx, partialD j (fun y => ∑ i : Idx, (centreField LC y i : ℂ) *
      curlOf c2 (liftStream Ψ c₀) y i) x =
      (centreField LC x 0 : ℂ) * W0 (axis j) + curlOf c2 (liftStream Ψ c₀) x 0 * B0 (axis j) +
        ((centreField LC x 1 : ℂ) * W1 (axis j) + curlOf c2 (liftStream Ψ c₀) x 1 * B1 (axis j)) :=
    fun j => by
      rw [ConvPt.partialD_of_hasFDerivAt hHs]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have g00 := ConvPt.partialD_G hB0 hW0 hW0 hB0 0
  have g10 := ConvPt.partialD_G hB1 hW0 hW1 hB0 1
  have g01 := ConvPt.partialD_G hB0 hW1 hW0 hB1 0
  have g11 := ConvPt.partialD_G hB1 hW1 hW1 hB1 1
  have gh0 := gh 0
  have gh1 := gh 1
  simp only [Fin.sum_univ_two] at gh0 gh1 ⊢
  constructor
  · linear_combination ((Real.sqrt κ : ℝ) : ℂ) * hvd0 + key.1 - (LC : ℂ) * g00 - (LC : ℂ) * g10 +
      (LC : ℂ) * gh0
  · linear_combination ((Real.sqrt κ : ℝ) : ℂ) * hvd1 + key.2.1 - (LC : ℂ) * g01 - (LC : ℂ) * g11 +
      (LC : ℂ) * gh1

end SepRep
end Karman.Wake

#print axioms Karman.Wake.SepRep.evenExt_transFlat
#print axioms Karman.Wake.SepRep.oddExt_transFlat
#print axioms Karman.Wake.SepRep.core_full
#print axioms Karman.Wake.SepRep.direct_full
