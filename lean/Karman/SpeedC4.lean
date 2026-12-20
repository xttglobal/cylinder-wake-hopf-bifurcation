import Karman.VariationC4

/-!
# The block of the `speed` binder at one λ, from field statements

`cylinder_wake`'s `speed` binder asks, at a crossing λ, for the four scalar clauses
⟨y, W x⟩ = λ_c (u + v) with ‖u‖ ≤ (…)·a, ‖v‖ ≤ (…)·b (a = .00000684, b = .000466), W the movement. They follow
from `move_pair_concrete`'s data (‖f‖ ≤ a, ‖h‖ ≤ b and the bounds on P, Q), with W_f holomorphic by
`frozenWae_contDiffAt` and the inner L⁴ clause by `inner_L4_of_c4`.
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Filter Metric
open scoped Topology

theorem speed_block (TA : TrialData.TrialArchive) (g : ℝ → Point → Idx → ℝ) {l : ℝ} (hl : 1 < l)
    (sw : ℕ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g' : Point → Idx → ℝ) (hg'm : Measurable g') {B : ℝ} (hg'B : ∀ x k, |g' x k| ≤ B)
    (hder : HasDerivAt (fun s => transOpOf (g s)) (transOpOf g') l)
    {K : NNReal} (hK : LipschitzWith K g') (htr : ∀ x, radius x = 1 → g' x = 0)
    (hE : ∫ x in Annulus.annulus 1600, Annulus.gradSq g' x ≤ a ^ 2)
    (hout : ∀ x, x ∉ innerSet → g' x 0 ^ 2 + g' x 1 ^ 2 ≤ b ^ 2)
    (hUZ : let A := trialPencil TA (fun s => realW (g s) s) l
      let t := selected A.scalar
      ‖inner ℂ (A.Z (star t)) (transOpOf (innerSet.indicator g') (A.U t))‖ ≤ sw 2 * a ∧
      ‖inner ℂ (A.Z (star t)) (transOpOf (innerSetᶜ.indicator g') (A.U t))‖ ≤ sw 8 * b)
    (hZ : let A := trialPencil TA (fun s => realW (g s) s) l
      let t := selected A.scalar
      ∀ x, ‖inner ℂ (A.Z (star t)) (transOpOf (innerSet.indicator g') x)‖ ≤ sw 1 * ‖x‖ / 0.186 * a ∧
      ‖inner ℂ (A.Z (star t)) (transOpOf (innerSetᶜ.indicator g') x)‖ ≤ sw 7 * ‖x‖ / 0.186 * b)
    (hU : let A := trialPencil TA (fun s => realW (g s) s) l
      let t := selected A.scalar
      ∀ y, ‖inner ℂ y (transOpOf (innerSet.indicator g') (A.U t))‖ ≤ sw 0 * ‖y‖ * a ∧
      ‖inner ℂ y (transOpOf (innerSetᶜ.indicator g') (A.U t))‖ ≤ sw 6 * ‖y‖ * b) :
    let A := trialPencil TA (fun s => realW (g s) s) l
    let t := selected A.scalar
    let W := movement (trialPencil TA (fun s => realW (g s) s))
      (trialFrozen TA (fun l z => frozenWae (g l) l z)) l
    ((∃ u v : ℂ, inner ℂ (A.Z (star t)) (W (A.U t)) = (LC : ℂ) * (u + v) ∧
        ‖u‖ ≤ sw 2 * a ∧ ‖v‖ ≤ sw 8 * b) ∧
      (∀ x, ∃ u v : ℂ, inner ℂ (A.Z (star t)) (W x) = (LC : ℂ) * (u + v) ∧
        ‖u‖ ≤ sw 1 * ‖x‖ / 0.186 * a ∧ ‖v‖ ≤ sw 7 * ‖x‖ / 0.186 * b) ∧
      (∀ y, ∃ u v : ℂ, inner ℂ y (W (A.U t)) = (LC : ℂ) * (u + v) ∧
        ‖u‖ ≤ sw 0 * ‖y‖ * a ∧ ‖v‖ ≤ sw 6 * ‖y‖ * b) ∧
      (∀ x y, ∃ u v : ℂ, inner ℂ y (W x) = (LC : ℂ) * (u + v) ∧
        ‖u‖ ≤ 92 * ‖x‖ * ‖y‖ * a ∧ ‖v‖ ≤ ‖x‖ * ‖y‖ / 0.186 * b)) := by
  intro A t W
  have hWf : DifferentiableAt ℂ (fun z => frozenWae (g l) l z) (l : ℂ) :=
    (frozenWae_contDiffAt (g l) hl (mem_closedBall_self (by norm_num))).differentiableAt (by norm_num)
  obtain ⟨hinI, hin⟩ := inner_L4_of_c4 hK htr hE
  obtain ⟨f, h, P, Q, hf, hh, hid, h1, h2, h3, h4⟩ := move_pair_concrete TA g (by linarith) g' hg'm hg'B
    hder hWf ha hb hinI hin hout (A.U t) (A.Z (star t)) sw hUZ hZ hU
  have kf : ∀ (p : ℂ) (c : ℝ), ‖p‖ ≤ c → ‖f p‖ ≤ c * a := fun p c hp =>
    (f.le_opNorm p).trans ((mul_le_mul hf hp (norm_nonneg _) ha.le).trans_eq (mul_comm _ _))
  have kh : ∀ (p : ℂ) (c : ℝ), ‖p‖ ≤ c → ‖h p‖ ≤ c * b := fun p c hp =>
    (h.le_opNorm p).trans ((mul_le_mul hh hp (norm_nonneg _) hb.le).trans_eq (mul_comm _ _))
  exact ⟨⟨_, _, hid _ _, kf _ _ h1.1, kh _ _ h1.2⟩,
    fun x => ⟨_, _, hid _ _, kf _ _ (h2 x).1, kh _ _ (h2 x).2⟩,
    fun y => ⟨_, _, hid _ _, kf _ _ (h3 y).1, kh _ _ (h3 y).2⟩,
    fun x y => ⟨_, _, hid _ _, kf _ _ (h4 x y).1, kh _ _ (h4 x y).2⟩⟩

#print axioms speed_block

end Karman.Wake
