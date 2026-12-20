import Karman.TestConv
import Karman.TestResidual
import Karman.TestAE

namespace Karman.Wake
open MeasureTheory
open scoped ContDiff

/-- The scalar weak momentum identities give the steady equation almost everywhere. -/
theorem test_momentum (s : Flow) (q l : ℝ) (hv : Derivatives s.vel) (hp : D1 q s.pr)
    (hc : ContinuousOn s.vel.u Ω)
    (h : ∀ (k : Idx) (φ : Point → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      -(∫ x, partialD 0 φ x * s.vel.d 0 x k ∂dx) - (∫ x, partialD 1 φ x * s.vel.d 1 x k ∂dx) +
      l * ((∫ x, φ x * s.vel.d 0 x k ∂dx) - (∫ x, φ x * conv s.vel.u s.vel x k ∂dx)) +
      (∫ x, partialD k φ x * s.pr.p x ∂dx) = 0) :
    ∀ᵐ x ∂dx, ∀ k, lap s.vel x k + l * (s.vel.d 0 x k - conv s.vel.u s.vel x k) =
      s.pr.grad x k := by
  refine ae_all_iff.mpr fun k => ?_
  have hn := test_conv s.vel hv hc k
  refine (test_ae _ (test_residual s q l hv hp k hn) ?_).mono fun x hx => sub_eq_zero.mp hx
  intro φ hd hs hu
  have pair (f : Point → ℝ) (hf : LocallyIntegrableOn f Ω dx) :=
    test_integrable f φ hf hd.continuous hs hu
  have hdd (i : Idx) := pair _ (hv.2 i i k).2.1
  have hΔ := (hdd 0).fun_add (hdd 1)
  have hd₀ := pair _ (hv.1 0 k).2.1
  have hc₀ := pair _ hn
  have hl : Integrable (fun x => l * (φ x * s.vel.d 0 x k - φ x * conv s.vel.u s.vel x k)) dx :=
    (hd₀.sub hc₀).const_mul l
  have hg := pair _ (hp.1 k).2.1
  have hw (i : Idx) : (∫ x, partialD i φ x * s.vel.d i x k ∂dx) =
      -(∫ x, φ x * s.vel.dd i i x k ∂dx) := by
    simpa only [smul_eq_mul] using (hv.2 i i k).2.2 φ hd hs hu
  have hwₚ : (∫ x, partialD k φ x * s.pr.p x ∂dx) = -(∫ x, φ x * s.pr.grad x k ∂dx) := by
    simpa only [smul_eq_mul] using (hp.1 k).2.2 φ hd hs hu
  calc
    _ = ∫ x, (φ x * s.vel.dd 0 0 x k + φ x * s.vel.dd 1 1 x k) +
        l * (φ x * s.vel.d 0 x k - φ x * conv s.vel.u s.vel x k) - φ x * s.pr.grad x k ∂dx := by
      apply integral_congr_ae
      filter_upwards with x
      rw [mul_sub, mul_add, lap, mul_add, mul_left_comm (φ x) l, mul_sub (φ x)]
    _ = 0 := by
      rw [integral_sub (hΔ.fun_add hl) hg, integral_add hΔ hl, integral_add (hdd 0) (hdd 1),
        integral_const_mul, integral_sub hd₀ hc₀]
      simpa only [hw, hwₚ, sub_eq_add_neg, neg_neg] using h k φ hd hs hu

#print axioms test_momentum

end Karman.Wake
