import Karman.ConvCartIBP

/-! # The Lipschitz hypotheses of `convZero_direct` from a bounded Lipschitz representative

If every component of `b` is Lipschitz and bounded on the plane, the products `bᵢV_j + Vᵢb_j` and `b·V` with
a trial field `V` (Lipschitz, compact support, hence bounded) are Lipschitz (`lip_products`).
-/

noncomputable section
namespace Karman.Wake
namespace Stress
open MeasureTheory Set Filter
open scoped ComplexConjugate Real NNReal

lemma lip_mul {f g : Point → ℂ} {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    {Bf Bg : ℝ≥0} (hBf : ∀ x, ‖f x‖ ≤ Bf) (hBg : ∀ x, ‖g x‖ ≤ Bg) :
    LipschitzWith (Bf * Kg + Bg * Kf) (fun x => f x * g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm]
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [e]
  have h1 : ‖g x - g y‖ ≤ Kg * dist x y := by rw [← dist_eq_norm]; exact hg.dist_le_mul x y
  have h2 : ‖f x - f y‖ ≤ Kf * dist x y := by rw [← dist_eq_norm]; exact hf.dist_le_mul x y
  calc ‖f x * (g x - g y) + g y * (f x - f y)‖
      ≤ ‖f x‖ * ‖g x - g y‖ + ‖g y‖ * ‖f x - f y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ Bf * (Kg * dist x y) + Bg * (Kf * dist x y) :=
        add_le_add (mul_le_mul (hBf x) h1 (norm_nonneg _) (NNReal.coe_nonneg _))
          (mul_le_mul (hBg y) h2 (norm_nonneg _) (NNReal.coe_nonneg _))
    _ = ((Bf * Kg + Bg * Kf : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- A trial field is bounded and its components are Lipschitz. -/
lemma testSol_bdd_lip (V : VK.TestSol κ₁) :
    ∃ (B KV : ℝ≥0), (∀ x j, ‖V.val x j‖ ≤ B) ∧ ∀ j, LipschitzWith KV (fun x => V.val x j) := by
  obtain ⟨K, hK⟩ := V.lip.1
  obtain ⟨C, hC⟩ := hK.continuous.bounded_above_of_compact_support V.lip.2.1
  refine ⟨C.toNNReal, K, fun x j => ?_, fun j => ?_⟩
  · calc ‖V.val x j‖ ≤ ‖V.val x‖ := norm_le_pi_norm (V.val x) j
      _ ≤ C := hC x
      _ ≤ C.toNNReal := Real.le_coe_toNNReal C
  · exact LipschitzWith.of_dist_le_mul fun x y =>
      (dist_le_pi_dist (V.val x) (V.val y) j).trans (hK.dist_le_mul x y)

/-- **The Lipschitz hypotheses (L1), (L2) of `convZero_direct`** from a bounded Lipschitz `b`. -/
theorem lip_products {b : Point → Idx → ℝ} {Kb Bb : ℝ≥0}
    (hbL : ∀ i, LipschitzWith Kb (fun x => (b x i : ℂ))) (hbB : ∀ x i, ‖(b x i : ℂ)‖ ≤ Bb)
    (V : VK.TestSol κ₁) :
    (∃ K : Idx → Idx → ℝ≥0, ∀ i j, LipschitzWith (K i j) (fun x => (b x i : ℂ) * V.val x j +
      V.val x i * (b x j : ℂ))) ∧
    ∃ Kh : ℝ≥0, LipschitzWith Kh (fun x => ∑ i : Idx, (b x i : ℂ) * V.val x i) := by
  obtain ⟨B, KV, hB, hL⟩ := testSol_bdd_lip V
  have hm : ∀ i j, LipschitzWith (Bb * KV + B * Kb) (fun x => (b x i : ℂ) * V.val x j) :=
    fun i j => lip_mul (hbL i) (hL j) (fun x => hbB x i) (fun x => hB x j)
  have hm' : ∀ i j, LipschitzWith (B * Kb + Bb * KV) (fun x => V.val x i * (b x j : ℂ)) :=
    fun i j => lip_mul (hL i) (hbL j) (fun x => hB x i) (fun x => hbB x j)
  refine ⟨⟨fun _ _ => (Bb * KV + B * Kb) + (B * Kb + Bb * KV), fun i j => (hm i j).add (hm' i j)⟩,
    (Bb * KV + B * Kb) + (Bb * KV + B * Kb), ?_⟩
  have e : (fun x => ∑ i : Idx, (b x i : ℂ) * V.val x i) =
      fun x => (b x 0 : ℂ) * V.val x 0 + (b x 1 : ℂ) * V.val x 1 :=
    funext fun x => Fin.sum_univ_two _
  rw [e]
  exact (hm 0 0).add (hm 1 1)

/-- **Order 0, direct side, from a bounded Lipschitz representative of `transportField l` and the pointwise
identity (P) alone.** -/
theorem convZero_direct_lip {l : ℝ} {A : TrialData.TrialArchive} {k : Fin 2} (hk : k ≠ 1) {n : Fin 6}
    {w : VK.TestSol κ₁} {b : Point → Idx → ℝ} (hb : ∀ᵐ x ∂dx, ∀ i, b x i = transportField l x i)
    {Kb Bb : ℝ≥0} (hbL : ∀ i, LipschitzWith Kb (fun x => (b x i : ℂ)))
    (hbB : ∀ x i, ‖(b x i : ℂ)‖ ≤ Bb)
    (hpt : ∀ᵐ x ∂dx, flatPair (convP (fieldAt l) false 0 (trialLap A k n) (trialDx A k n)
        (trialDt A k n)) w.val x = (LC : ℂ) * ∑ j : Idx, conj (w.val x j) *
        ((∑ i : Idx, partialD i (fun y => (b y i : ℂ) * (trialSol A k n).val y j +
          (trialSol A k n).val y i * (b y j : ℂ)) x) -
        partialD j (fun y => ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x)) :
    convLHS A (fieldAt l) k n 0 w = (LC : ℂ) * transForm (transportField l) (trialSol A k n) w := by
  obtain ⟨⟨K, hG⟩, Kh, hh⟩ := lip_products hbL hbB (trialSol A k n)
  exact convZero_direct hk hb hG hh hpt

/-- **Order 0, adjoint side, with `h = λ_c b·V`** (its Lipschitz property from a bounded Lipschitz `b`). -/
theorem convZero_adjoint_lip {l : ℝ} {A : TrialData.TrialArchive} {k : Fin 2} (hk : k = 1) {n : Fin 6}
    {w : VK.TestSol κ₁} {b : Point → Idx → ℝ} (hb : ∀ᵐ x ∂dx, ∀ i, b x i = transportField l x i)
    {Kb Bb : ℝ≥0} (hbL : ∀ i, LipschitzWith Kb (fun x => (b x i : ℂ)))
    (hbB : ∀ x i, ‖(b x i : ℂ)‖ ≤ Bb) {φ : Point → ℂ} {Kφ : ℝ≥0} (hφ : LipschitzWith Kφ φ)
    (hpt : ∀ᵐ x ∂dx, flatPair (convP (fieldAt l) true 0 (trialLap A k n) (trialDx A k n)
        (trialDt A k n)) w.val x =
      (conj (VK.curlAt w.val x) * φ x - conj (w.val x 0) * partialD 1 φ x +
        conj (w.val x 1) * partialD 0 φ x + ∑ j : Idx, conj (w.val x j) *
          partialD j (fun y => (LC : ℂ) * ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) x) +
      -((LC : ℂ) * ∑ i : Idx, ∑ j : Idx, conj (w.val x j) * ((b x i : ℂ) *
        (partialD i (trialSol A k n).val x j + partialD j (trialSol A k n).val x i)))) :
    convLHS A (fieldAt l) k n 0 w =
      (LC : ℂ) * conj (transForm (transportField l) w (trialSol A k n)) := by
  obtain ⟨-, Kh, hh⟩ := lip_products hbL hbB (trialSol A k n)
  have hh' : LipschitzWith (‖(LC : ℂ)‖₊ * Kh)
      (fun y => (LC : ℂ) * ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have e : (LC : ℂ) * ∑ i : Idx, (b x i : ℂ) * (trialSol A k n).val x i -
        (LC : ℂ) * ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i =
        (LC : ℂ) * (∑ i : Idx, (b x i : ℂ) * (trialSol A k n).val x i -
          ∑ i : Idx, (b y i : ℂ) * (trialSol A k n).val y i) := by ring
    have h1 := hh.dist_le_mul x y
    rw [dist_eq_norm] at h1
    rw [dist_eq_norm, e, norm_mul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  exact convZero_adjoint hk hb hφ hh' hpt

end Stress
end Karman.Wake

#print axioms Karman.Wake.Stress.lip_mul
#print axioms Karman.Wake.Stress.lip_products
#print axioms Karman.Wake.Stress.convZero_direct_lip
#print axioms Karman.Wake.Stress.convZero_adjoint_lip
