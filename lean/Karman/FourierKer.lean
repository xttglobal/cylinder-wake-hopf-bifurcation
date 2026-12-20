import Karman.Statement
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

namespace Karman.Wake
open MeasureTheory Filter

/-- Simplicity at the first harmonic and the higher resolvent estimates identify
the real kernel. The quarter-period direction `d` has multiplier `-I`. -/
theorem fourier_ker {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l w : ℝ} {u : Jet ℝ}
    (hh : H2 l w u) (T : X →L[ℝ] Y) (v d : X) (F : ℕ → X → Jet ℂ)
    (hv : T v = 0) (hd : T d = 0)
    (hF : ∀ k : ℕ, 1 ≤ k → ∀ x, T x = 0 →
      Shifted l u (k * ((w : ℂ) * Complex.I)) (F k x) 0)
    (hi : ∀ x, T x = 0 → (∀ k : ℕ, 1 ≤ k → (F k x).u =ᵐ[dx] 0) → x = 0)
    (hn : ¬ (F 1 v).u =ᵐ[dx] 0)
    (hl : ∀ x (a b : ℝ), (F 1 (x - (a • v + b • d))).u =ᵐ[dx]
      (F 1 x).u - ((a : ℂ) - (b : ℂ) * Complex.I) • (F 1 v).u) :
    ∀ x, T x = 0 → ∃ a b : ℝ, x = a • v + b • d := by
  intro x hx
  obtain ⟨_, ⟨z, _, _, hspan, _⟩, hres⟩ := hh
  have hfirst (y : X) (hy : T y = 0) :
      Shifted l u (w * Complex.I) (F 1 y) 0 := by
    simpa only [Nat.cast_one, one_mul] using hF 1 le_rfl y hy
  obtain ⟨r, hr⟩ := hspan _ (hfirst v hv)
  obtain ⟨s, hs⟩ := hspan _ (hfirst x hx)
  have hr0 : r ≠ 0 := by
    intro h
    apply hn
    simpa only [h, zero_smul] using hr
  let c := s / r
  have hker : T (x - (c.re • v + (-c.im) • d)) = 0 := by
    rw [map_sub, map_add, map_smul, map_smul, hv, hd, hx, smul_zero, smul_zero, add_zero, sub_zero]
  refine ⟨c.re, -c.im, sub_eq_zero.mp (hi _ hker ?_)⟩
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | hk'
  · refine (hl x c.re (-c.im)).trans ?_
    rw [Complex.ofReal_neg, neg_mul, sub_neg_eq_add, Complex.re_add_im]
    filter_upwards [hs, hr] with p hp hq
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hp hq ⊢
    rw [hp, hq, smul_smul, show c * r = s from div_mul_cancel₀ _ hr0, sub_self]
  · obtain ⟨C, _, hbound⟩ := (hres k hk').2.1
    have hmode := hF k hk _ hker
    have h := hbound _ 0 hmode
    rw [lpNorm_zero, mul_zero] at h
    exact (lpNorm_eq_zero hmode.2.1.1 two_ne_zero).mp (le_antisymm h lpNorm_nonneg)

#print axioms fourier_ker

end Karman.Wake
