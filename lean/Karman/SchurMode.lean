import Karman.BlockRoot
import Karman.WeakSimple
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! A simple Schur zero gives a simple mode of the shifted wake equation. -/

namespace Karman.Wake

open MeasureTheory Filter
open scoped Topology

/-- Translate the scalar zero to the origin of the weak pencil and lift the
resulting kernel generator and range obstruction to the strong equation. -/
theorem schur_mode {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L M : E →L[ℂ] E) (p : ℂ → E) (z : ℂ → E →L[ℂ] ℂ)
    (α : E →L[ℂ] ℂ) (ha : α (p 0) ≠ 0)
    (hc : ∀ x, α x = 0 → L x = 0 → x = 0)
    (hp : DifferentiableAt ℂ p 0) (hzd : DifferentiableAt ℂ z 0)
    (hzc : ∀ x, α x = 0 → z 0 (L x) = 0)
    (q : E) (hq : z 0 q ≠ 0) (hline : ∃ c : ℂ, L (p 0) = c • q)
    (j : ℂ → ℂ) (t0 : ℂ)
    (hj : (fun t => j (t0 + t)) =ᶠ[𝓝 0] fun t => z t (L (p t) + t • M (p t)))
    (hj₀ : j t0 = 0) (hd : deriv j t0 ≠ 0)
    {l : ℝ} {u : Jet ℝ} {mu : ℂ} (V : Jet ℂ → E)
    (hs : ∀ x, L x = 0 → ∃ v, Shifted l u mu v 0 ∧ V v = x)
    (hz : ∀ v, Z v → v.u =ᵐ[dx] 0 → V v = 0)
    (hgraph : ∀ v, Shifted l u mu v 0 → L (V v) = 0)
    (he : ∀ v w, Z v → Z w → ∀ c : ℂ, V w = c • V v → w.u =ᵐ[dx] c • v.u)
    (hjordan : ∀ v w, Shifted l u mu v 0 → Shifted l u mu w v.u →
      ∃ a : ℂ, a ≠ 0 ∧ L (V w) = a • M (V v)) : Simple l u mu := by
  have hroot : j (t0 + 0) = 0 := by rwa [add_zero]
  have hd₀ : deriv (fun t => j (t0 + t)) 0 ≠ 0 := by
    rwa [deriv_comp_const_add, add_zero]
  have hweak := block_root_of_simple_zero L M p z α ha hc hp hzd hzc q hq hline
    (fun t => j (t0 + t)) hj hroot hd₀
  have hL : L (p 0) = 0 := by
    obtain ⟨c, hqline⟩ := hline
    have hzero := hj.eq_of_nhds.symm.trans hroot
    rw [zero_smul, add_zero, hqline, map_smul, smul_eq_mul] at hzero
    rw [hqline, (mul_eq_zero.mp hzero).resolve_right hq, zero_smul]
  exact simple_of_weak L M (p 0) V hweak hL hs hz hgraph he hjordan

#print axioms schur_mode

end Karman.Wake
