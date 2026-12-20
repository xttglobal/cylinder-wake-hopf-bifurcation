import Karman.SmallRoot
import Karman.SpeedMove
import Karman.CauchySpeed

/-! # The scalar jet and the selected eigenvalue in physical coordinates -/

noncomputable section
namespace Karman.Wake
open Metric

/-- Choose a root in the unit disc wherever there is one. The choice is
independent of the selection rule on the verified parameter interval. -/
def selected (j : ℂ → ℂ) : ℂ := by
  classical
  exact if h : ∃ t ∈ closedBall (0 : ℂ) 1, j t = 0 then h.choose else 0

def pencilValue (l : ℝ) (t : ℂ) := refMu l + (l : ℂ) / LC * T0 * t

def tracked (j : ℝ → ℂ → ℂ) (l : ℝ) := pencilValue l (selected (j l))

/-- Pass from the uniform comparison of the true scalar Schur complement
with its trial linear term to an isolated simple zero. -/
theorem jet_root {j : ℂ → ℂ} {A : ℂ} (ha : 0.0000167 < ‖A‖)
    (hd : DifferentiableOn ℂ j (closedBall 0 1))
    (hb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖j z - A * z‖ < 0.068 * ‖A‖) :
    ‖selected j‖ < 0.068 ∧ j (selected j) = 0 ∧ deriv j (selected j) ≠ 0 ∧
    ‖deriv j (selected j) - A‖ ≤ 0.068 / 0.932 * ‖A‖ ∧
    ∀ t : ℂ, ‖t‖ < 1 → j t = 0 → selected j = t := by
  have hp : 0 < ‖A‖ := lt_trans (by norm_num) ha
  have hn := norm_pos_iff.mp hp
  let e : ℂ → ℂ := fun z => -(j z - A * z) / A
  have he : DifferentiableOn ℂ e (closedBall 0 1) :=
    (hd.sub (differentiableOn_id.const_mul A)).neg.div_const A
  have hsmall (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : ‖e z‖ < 0.068 := by
    change ‖-(j z - A * z) / A‖ < 0.068
    rw [norm_div, norm_neg]
    exact (div_lt_iff₀ hp).mpr (hb z hz)
  have hz (z : ℂ) : e z = z ↔ j z = 0 := by
    change -(j z - A * z) / A = z ↔ _
    rw [div_eq_iff hn, neg_sub, mul_comm z A, sub_eq_self]
  obtain ⟨⟨x, ⟨hx, hx'⟩, hu⟩, _⟩ := small_root e he
    (fun z h => (hsmall z h).trans (by norm_num))
  have ex : ∃ t ∈ closedBall (0 : ℂ) 1, j t = 0 := ⟨x, hx, (hz x).mp hx'⟩
  have hs : selected j ∈ closedBall (0 : ℂ) 1 ∧ j (selected j) = 0 := by
    rw [selected, dif_pos ex]
    exact ex.choose_spec
  have hfix := (hz _).mpr hs.2
  have ht := hsmall _ hs.1
  rw [hfix] at ht
  have hder := jet_derivative_loss hd ht.le (fun z h => (hb z h).le)
  refine ⟨ht, hs.2, ?_, hder, ?_⟩
  · intro hzero
    rw [hzero, zero_sub, norm_neg] at hder
    exact (not_le_of_gt (mul_lt_of_lt_one_left hp (by norm_num))) hder
  · intro t h hzero
    have ht' : t ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall, dist_zero_right]; exact h.le
    exact (hu _ ⟨hs.1,hfix⟩).trans (hu t ⟨ht',(hz _).mpr hzero⟩).symm

theorem tracked_band {j : ℝ → ℂ → ℂ} {l : ℝ} (hl : l ∈ J)
    (ht : ‖selected (j l)‖ < 0.068) :
    0 < (tracked j l).im ∧ |LC / l * (tracked j l).im - 8.5561| < 0.00251 :=
  frequency_band hl (ht.trans (by norm_num)) rfl

#print axioms jet_root
#print axioms tracked_band
end Karman.Wake
