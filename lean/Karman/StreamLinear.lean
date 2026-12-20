import Karman.CompressedFields

/-! # Stream fields are linear in the stream; the compression difference is one stream field

Step 1 of the `hCompression` reduction (`notes/lean/compressed-trials-spec.md`, addendum): for the trial and the
compressed trial of the same side and order, `V l j − C₀ l j` is the stream field of `trialPsi d`, d the difference
of the two coefficient vectors. With `inner_streamField_even` (StreamNorm.lean) its squared norm is then the
half-strip integral of the stream `trialPsi d`.
-/

noncomputable section
namespace Karman.Wake
open TrialData TrialStream

theorem StreamHyp.sub {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξL : ℝ} (h₁ : StreamHyp Ψ₁ c₁ ξL)
    (h₂ : StreamHyp Ψ₂ c₂ ξL) : StreamHyp (Ψ₁ - Ψ₂) (c₁ - c₂) ξL where
  diff := h₁.diff.sub h₂.diff
  lip := by
    obtain ⟨K₁, hK₁⟩ := h₁.lip
    obtain ⟨K₂, hK₂⟩ := h₂.lip
    refine ⟨K₁ + K₂, ?_⟩
    have he : fderiv ℝ (Ψ₁ - Ψ₂) = fun w => fderiv ℝ Ψ₁ w - fderiv ℝ Ψ₂ w :=
      funext fun w => fderiv_sub (h₁.diff w) (h₂.diff w)
    rw [he]
    exact hK₁.sub hK₂
  bound := by
    obtain ⟨M₁, hM₁⟩ := h₁.bound
    obtain ⟨M₂, hM₂⟩ := h₂.bound
    refine ⟨M₁ + M₂, fun w => ?_⟩
    rw [fderiv_sub (h₁.diff w) (h₂.diff w)]
    exact (norm_sub_le _ _).trans (add_le_add (hM₁ w) (hM₂ w))
  periodic w := by simp [h₁.periodic w, h₂.periodic w]
  wall w hw := by simp [h₁.wall w hw, h₂.wall w hw]
  far w hw := by simp [h₁.far w hw, h₂.far w hw]

theorem liftStream_sub (Ψ₁ Ψ₂ : ℂ → ℂ) (c₁ c₂ : ℂ) :
    liftStream (Ψ₁ - Ψ₂) (c₁ - c₂) = liftStream Ψ₁ c₁ - liftStream Ψ₂ c₂ := by
  funext p
  simp only [liftStream, Pi.sub_apply]
  split_ifs <;> rfl

theorem curlOf_sub (c : ℂ) {ψ₁ ψ₂ : Point → ℂ} (h₁ : Differentiable ℝ ψ₁) (h₂ : Differentiable ℝ ψ₂) :
    curlOf c (ψ₁ - ψ₂) = curlOf c ψ₁ - curlOf c ψ₂ := by
  funext p k
  simp only [curlOf, Pi.sub_apply, fderiv_sub (h₁ p) (h₂ p), sub_apply]
  split_ifs <;> ring

theorem TestSol.val_sub' {κ : ℝ} (u v : VK.TestSol κ) : (u - v).val = u.val - v.val := rfl

/-- Stream fields of a common ξL subtract as their streams. -/
theorem streamField_sub {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξL : ℝ} (h₁ : StreamHyp Ψ₁ c₁ ξL)
    (h₂ : StreamHyp Ψ₂ c₂ ξL) (h : StreamHyp (Ψ₁ - Ψ₂) (c₁ - c₂) ξL) (κ : ℝ) :
    streamField (Ψ₁ - Ψ₂) (c₁ - c₂) ξL h κ = streamField Ψ₁ c₁ ξL h₁ κ - streamField Ψ₂ c₂ ξL h₂ κ := by
  apply VK.TestSol.ext
  rw [TestSol.val_sub', streamField_val, streamField_val, streamField_val, liftStream_sub,
    curlOf_sub _ h₁.differentiable_liftStream h₂.differentiable_liftStream]

theorem trialPsi_sub (x y : ℕ → ℂ) : trialPsi (x - y) = trialPsi x - trialPsi y := by
  funext w
  simp only [trialPsi, psiAt, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- The difference of the trial fields of two stream vectors is the trial field of the difference. -/
theorem toVκ_streamField_trial_sub (x y : ℕ → ℂ) (κ : ℝ) [Fact (0 < κ)] :
    VK.toVκ κ (streamField (trialPsi x) (x 0) ξL (trial_streamHyp x) κ) -
        VK.toVκ κ (streamField (trialPsi y) (y 0) ξL (trial_streamHyp y) κ) =
      VK.toVκ κ (streamField (trialPsi (x - y)) ((x - y) 0) ξL (trial_streamHyp (x - y)) κ) := by
  have hs : streamField (trialPsi (x - y)) ((x - y) 0) ξL (trial_streamHyp (x - y)) κ =
      streamField (trialPsi x) (x 0) ξL (trial_streamHyp x) κ -
        streamField (trialPsi y) (y 0) ξL (trial_streamHyp y) κ := by
    apply VK.TestSol.ext
    rw [TestSol.val_sub', streamField_val, streamField_val, streamField_val, trialPsi_sub,
      Pi.sub_apply, liftStream_sub, curlOf_sub _ (trial_streamHyp x).differentiable_liftStream
        (trial_streamHyp y).differentiable_liftStream]
  rw [hs, VK.toVκ, VK.toVκ, VK.toVκ, UniformSpace.Completion.coe_sub]
  rfl

/-- `V l j − C₀ l j` is the stream field of the coefficient difference (l < 2, j ∈ {0, 1, 3}). -/
theorem trialV_sub_C0 (A : TrialArchive) (C : Compressed.CompressedArchive) {l j : ℕ} (hl : l < 2)
    (hj : j = 0 ∨ j = 1 ∨ j = 3) :
    ∃ d : ℕ → ℂ, trialV A l j - Compressed.C0 C l j =
      VK.toVκ (rotKappa 1) (streamField (trialPsi d) (d 0) ξL (trial_streamHyp d) (rotKappa 1)) := by
  have hj6 : j < 6 := by omega
  have ho : (if j = 3 then 2 else j) < 3 := by split_ifs <;> omega
  refine ⟨A.coeff ⟨l, hl⟩ ⟨j, hj6⟩ - Compressed.xc (C.coeff ⟨l, hl⟩ ⟨_, ho⟩), ?_⟩
  rw [trialV_eq A hl hj6, Compressed.C0, Compressed.compressedV, dif_pos ⟨hl, ho⟩,
    toVκ_streamField_trial_sub]

end Karman.Wake

#print axioms Karman.Wake.streamField_sub
#print axioms Karman.Wake.trialV_sub_C0
