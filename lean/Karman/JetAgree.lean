import Karman.TestAE
import Karman.TestResidual

namespace Karman.Wake
open MeasureTheory

/-- Equal fields have the same weak derivative in any fixed direction. -/
private theorem weak_field_agree {f g df dg : Field ℝ} (i : Idx)
    (hf : ∀ k, Weak i (fun x => f x k) (fun x => df x k))
    (hg : ∀ k, Weak i (fun x => g x k) (fun x => dg x k))
    (h : f =ᵐ[dx] g) : df =ᵐ[dx] dg := by
  suffices he : ∀ᵐ x ∂dx, ∀ k, df x k = dg x k from he.mono fun _ hx => funext hx
  refine ae_all_iff.mpr fun k => ?_
  have hf' := (hf k).2.1
  have hg' := (hg k).2.1
  refine (test_ae (fun x => df x k - dg x k) (hf'.sub hg') ?_).mono fun _ hx =>
    sub_eq_zero.mp hx
  intro φ hd hs hu
  simp only [mul_sub]
  rw [integral_sub (test_integrable _ φ hf' hd.continuous hs hu)
    (test_integrable _ φ hg' hd.continuous hs hu), sub_eq_zero]
  have hφ : (∫ x, partialD i φ x • f x k ∂dx) = ∫ x, partialD i φ x • g x k ∂dx := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]
  rw [(hf k).2.2 φ hd hs hu, (hg k).2.2 φ hd hs hu] at hφ
  simpa only [smul_eq_mul] using neg_inj.mp hφ

/-- The velocity determines every component of a jet up to a common null set. -/
theorem jet_agree (a b : Jet ℝ) (ha : Derivatives a) (hb : Derivatives b) (hu : a.u =ᵐ[dx] b.u) :
    ∀ᵐ x ∂dx, a.u x = b.u x ∧ (∀ i, a.d i x = b.d i x) ∧ (∀ i j, a.dd i j x = b.dd i j x) := by
  have hd (i : Idx) : a.d i =ᵐ[dx] b.d i := weak_field_agree i (ha.1 i) (hb.1 i) hu
  refine Filter.Eventually.and hu (Filter.Eventually.and (ae_all_iff.mpr hd) ?_)
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  exact weak_field_agree i (ha.2 i j) (hb.2 i j) (hd j)

#print axioms jet_agree

end Karman.Wake
