import Karman.MoveWeights
import Karman.MoveSlots

/-!
# Bridge from `MoveWeightsCertified` to the slots: the direct trial velocity, pointwise

`notes/lean/moving-weights-spec.md`, "Term-by-term match". At x = e^w (w = ξ + iθ), the trial combination
U₀ = `combU A s t` = Σ_{j<6} a_j V₀ⱼ has |U₀(x)|² = ½e^{−2ξ}(|Σ a_j Ψ_{j,ξ}|² + |Σ a_j Ψ_{j,θ}|²)(w)
(`vel_comb`), so |U₀(x)| ≤ 2^{-1/2}e^{−ξ} Σ_j |a_j| flatVel Ψ_j(w) (`sqrt_comb_le`), and on a cell (or its mirror
θ ↦ −θ, the streams being even in θ) this is ≤ 2^{-1/2}e^{−ξ}·`uC A i c` when every |a_j| ≤ 1.
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real
open scoped ENNReal
open Karman.Wake TrialStream JetData

/-- ‖−αA + βB‖² + ‖βA + αB‖² = (α² + β²)(‖A‖² + ‖B‖²) for real α, β. -/
lemma rot_sq (α β : ℝ) (A B : ℂ) :
    ‖-(α : ℂ) * A + (β : ℂ) * B‖ ^ 2 + ‖(β : ℂ) * A + (α : ℂ) * B‖ ^ 2 =
      (α ^ 2 + β ^ 2) * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Velocity of a combination of log-polar fields**, at x = e^w. -/
theorem vel_comb {n : ℕ} (Ψ : Fin n → ℂ → ℂ) (c₀ : Fin n → ℂ) {ξL : ℝ}
    (h : ∀ j, StreamHyp (Ψ j) (c₀ j) ξL) (c : ℂ) (a : Fin n → ℂ) {x : Point} {w : ℂ}
    (hz : toC x ≠ 0) (hw : Complex.exp w = toC x) :
    ‖∑ j, a j * curlOf c (liftStream (Ψ j) (c₀ j)) x 0‖ ^ 2 +
        ‖∑ j, a j * curlOf c (liftStream (Ψ j) (c₀ j)) x 1‖ ^ 2 =
      ‖c‖ ^ 2 * (Complex.normSq (toC x))⁻¹ *
        (‖∑ j, a j * dξ (Ψ j) w‖ ^ 2 + ‖∑ j, a j * dθ (Ψ j) w‖ ^ 2) := by
  set α := (toC x)⁻¹.im
  set β := (toC x)⁻¹.re
  have t0 : ∀ j, a j * curlOf c (liftStream (Ψ j) (c₀ j)) x 0 =
      c * (-(α : ℂ)) * (a j * dξ (Ψ j) w) + c * (β : ℂ) * (a j * dθ (Ψ j) w) := fun j => by
    rw [((h j).curlOf_liftStream_apply c hz hw).1]; ring
  have t1 : ∀ j, a j * curlOf c (liftStream (Ψ j) (c₀ j)) x 1 =
      -c * (β : ℂ) * (a j * dξ (Ψ j) w) + -c * (α : ℂ) * (a j * dθ (Ψ j) w) := fun j => by
    rw [((h j).curlOf_liftStream_apply c hz hw).2]; ring
  have e0 : ∑ j, a j * curlOf c (liftStream (Ψ j) (c₀ j)) x 0 =
      c * (-(α : ℂ) * ∑ j, a j * dξ (Ψ j) w + (β : ℂ) * ∑ j, a j * dθ (Ψ j) w) := by
    rw [Finset.sum_congr rfl fun j _ => t0 j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have e1 : ∑ j, a j * curlOf c (liftStream (Ψ j) (c₀ j)) x 1 =
      -c * ((β : ℂ) * ∑ j, a j * dξ (Ψ j) w + (α : ℂ) * ∑ j, a j * dθ (Ψ j) w) := by
    rw [Finset.sum_congr rfl fun j _ => t1 j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hab : α ^ 2 + β ^ 2 = (Complex.normSq (toC x))⁻¹ := by
    rw [← Complex.normSq_inv, Complex.normSq_apply]; ring
  rw [e0, e1, norm_mul, norm_mul, mul_pow, mul_pow, norm_neg, ← mul_add, rot_sq, hab]
  ring

/-- Minkowski for pairs: √(|Σ a X|² + |Σ a Y|²) ≤ Σ |a| √(|X|² + |Y|²). -/
lemma sqrt_comb_le {ι : Type*} (s : Finset ι) (a X Y : ι → ℂ) :
    √(‖∑ j ∈ s, a j * X j‖ ^ 2 + ‖∑ j ∈ s, a j * Y j‖ ^ 2) ≤
      ∑ j ∈ s, ‖a j‖ * √(‖X j‖ ^ 2 + ‖Y j‖ ^ 2) := by
  set u : ι → ℂ := fun j => (‖a j * X j‖ : ℂ) + (‖a j * Y j‖ : ℝ) * Complex.I
  have hu : ∀ j, ‖u j‖ = ‖a j‖ * √(‖X j‖ ^ 2 + ‖Y j‖ ^ 2) := fun j => by
    simp only [u, Complex.norm_add_mul_I, norm_mul, mul_pow]
    rw [← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hs : ∑ j ∈ s, u j = ((∑ j ∈ s, ‖a j * X j‖ : ℝ) : ℂ) + ((∑ j ∈ s, ‖a j * Y j‖ : ℝ) : ℂ) * Complex.I := by
    simp only [u, Finset.sum_add_distrib]; push_cast; rw [Finset.sum_mul]
  have h1 : √(‖∑ j ∈ s, a j * X j‖ ^ 2 + ‖∑ j ∈ s, a j * Y j‖ ^ 2) ≤ ‖∑ j ∈ s, u j‖ := by
    rw [hs, Complex.norm_add_mul_I]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    · exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  refine h1.trans ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => hu j)))

/-- The value of a finite sum of test fields. -/
lemma val_sum {κ : ℝ} (s : Finset ℕ) (f : ℕ → VK.TestSol κ) (x : Point) (k : Idx) :
    (∑ j ∈ s, f j).val x k = ∑ j ∈ s, (f j).val x k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, VK.TestSol.val_add, Pi.add_apply, Pi.add_apply, ih]

/-- The components of `combU` at x through the order streams `psi A 0 j`. -/
lemma combU_val (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ) (x : Point) (k : Idx) :
    (combU A s t).val x k = ∑ j : Fin 6, monoC s t j *
      curlOf (Real.sqrt 2 : ℂ)⁻¹ (liftStream (psi A 0 j) (A.coeff 0 j 0)) x k := by
  rw [combU, val_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [VK.TestSol.val_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, trialTS,
    dif_pos ⟨by norm_num, j.isLt⟩]
  rfl

/-- **Pointwise bound of the direct trial velocity by the flat velocities of the order streams.** -/
theorem combU_vel_le (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ)
    (ha : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1) {x : Point} {w : ℂ}
    (hz : toC x ≠ 0) (hw : Complex.exp w = toC x) :
    √(‖(combU A s t).val x 0‖ ^ 2 + ‖(combU A s t).val x 1‖ ^ 2) ≤
      (Real.sqrt 2)⁻¹ * Real.exp (-w.re) * ∑ j : Fin 6, flatVel (psi A 0 j) w := by
  rw [combU_val, combU_val,
    vel_comb (psi A 0) (fun j => A.coeff 0 j 0) (fun j => trial_streamHyp _) _ _ hz hw]
  have hn : (Complex.normSq (toC x))⁻¹ = Real.exp (-w.re) ^ 2 := by
    rw [← hw, Complex.normSq_eq_norm_sq, Complex.norm_exp, Real.exp_neg, inv_pow]
  have hc : ‖((Real.sqrt 2 : ℂ))⁻¹‖ = (Real.sqrt 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hc, hn, ← mul_pow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_left ((sqrt_comb_le _ _ _ _).trans ?_)
    (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (ha j)

#print axioms combU_vel_le

end Karman.Wake.MoveW
