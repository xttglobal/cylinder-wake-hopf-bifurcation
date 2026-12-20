import Karman.TrialStream
import Karman.TrialData
import Karman.CurlLift
import Karman.ConcretePencil
import Karman.ModeMass

/-! # The trial fields V k j and the real pencil from the pinned archive

`trialV A k j` is the jet trial field of side k (0 direct, 1 adjoint) and order j (0..5) as an element of
E₁ = V_κ(rotKappa 1): the stored coefficients `A.coeff k j` (`TrialData`, pinned by the program's SHA-256),
the log-polar stream `trialPsi` (`TrialStream`, a `StreamHyp` stream by `trial_streamHyp`), and the velocity
2^{-1/2}∇^⊥ψ̃ (`CurlLift.streamField`). This is `trial-stream-spec.md` §§1–6 as a Lean definition; nothing
about the data is assumed beyond the digest premise inside `TrialArchive`.

`trialPencil A W l` is the real pencil of `ConcretePencil` with these trials; the transport block W is still a
parameter (its base field is the next step of `concrete-layer.md`).
-/

noncomputable section
namespace Karman.Wake
open TrialData

/-- The trial field V k j from the archive (0 outside k < 2, j < 6). -/
def trialV (A : TrialArchive) (k j : ℕ) : VK.E₁ :=
  if h : k < 2 ∧ j < 6 then
    VK.toVκ (rotKappa 1)
      (streamField (trialPsi (A.coeff ⟨k, h.1⟩ ⟨j, h.2⟩)) (A.coeff ⟨k, h.1⟩ ⟨j, h.2⟩ 0)
        TrialStream.ξL (trial_streamHyp _) (rotKappa 1))
  else 0

theorem trialV_eq (A : TrialArchive) {k j : ℕ} (hk : k < 2) (hj : j < 6) :
    trialV A k j = VK.toVκ (rotKappa 1)
      (streamField (trialPsi (A.coeff ⟨k, hk⟩ ⟨j, hj⟩)) (A.coeff ⟨k, hk⟩ ⟨j, hj⟩ 0)
        TrialStream.ξL (trial_streamHyp _) (rotKappa 1)) := by
  rw [trialV, dif_pos ⟨hk, hj⟩]

/-- The real pencil with the archive's trials. -/
def trialPencil (A : TrialArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (l : ℝ) : StreamPencil VK.E₁ :=
  VK.realPencil (trialV A) W l

/-- The frozen pencil with the archive's trials. -/
def trialFrozen (A : TrialArchive) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁) (l : ℝ) (z : ℂ) :
    StreamPencil VK.E₁ :=
  VK.frozenPencil (trialV A) Wf l z

/-- With M = T0·𝒩 the mode norm of `hMass` is the L²(Ω) norm: `modeNorm A v = ‖ι v‖`. So `hMass` is the
program's enclosure of ‖ι C₀₀‖² (`modes.py:110–114`), a statement about an L² norm only. -/
theorem pencilAt_modeNorm (V : ℕ → ℕ → VK.E₁) (z : ℂ) (W : VK.E₁ →L[ℂ] VK.E₁) (v : VK.E₁) :
    modeNorm (VK.pencilAt V z W) v = ‖VK.ι (rotKappa 1) v‖ :=
  (mode_mass (VK.pencilAt V z W) (VK.ι (rotKappa 1)).toLinearMap
    (fun x y => VK.mass_clause.2 x y) v v).2

end Karman.Wake

#print axioms Karman.Wake.trialV_eq
#print axioms Karman.Wake.pencilAt_modeNorm
