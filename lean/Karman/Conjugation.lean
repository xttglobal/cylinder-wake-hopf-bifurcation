import Karman.Statement
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Complex conjugation preserves the graph of the real linearized wake operator
when the spectral parameter and the right-hand side are conjugated together. -/

noncomputable section
namespace Karman.Wake
open MeasureTheory Filter

private def conjJet (v : Jet ℂ) : Jet ℂ :=
  ⟨star v.u, star v.d, star v.dd⟩

private def conjPressure (p : Pressure ℂ) : Pressure ℂ :=
  ⟨star p.p, star p.grad⟩

private theorem star_integral_dx (f : Point → ℂ) :
    star (∫ x, f x ∂dx) = ∫ x, star (f x) ∂dx :=
  ((starL' ℝ : ℂ ≃L[ℝ] ℂ).integral_comp_comm f).symm

private theorem weak_conj {i : Idx} {f g : Point → ℂ} {S : Set Point}
    (h : Weak i f g S) : Weak i (star f) (star g) S := by
  let L := (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
  refine ⟨L.locallyIntegrableOn_comp h.1, L.locallyIntegrableOn_comp h.2.1, ?_⟩
  intro φ hφ hc hs
  have he := congrArg (star : ℂ → ℂ) (h.2.2 φ hφ hc hs)
  rw [star_neg, star_integral_dx, star_integral_dx] at he
  simpa only [Pi.star_apply, star_smul, star_trivial] using he

private theorem partialD_conj (i : Idx) (φ : Field ℂ) :
    partialD i (star φ) = star (partialD i φ) := by
  funext x
  change fderiv ℝ (fun y => star (φ y)) x (axis i) = star (fderiv ℝ φ x (axis i))
  rw [fderiv_star]
  rfl

private theorem test_conj {φ : Field ℂ} (h : Test φ) : Test (star φ) := by
  obtain ⟨hd, hc, hs, hdiv⟩ := h
  refine ⟨(starL' ℝ : (Idx → ℂ) ≃L[ℝ] (Idx → ℂ)).contDiff.comp hd,
    hc.comp_left (g := star) (star_zero _),
    (tsupport_comp_subset (g := star) (star_zero _) φ).trans hs, ?_⟩
  intro x
  rw [partialD_conj, partialD_conj]
  simpa only [Pi.star_apply, star_add, star_zero] using congrArg (star : ℂ → ℂ) (hdiv x)

-- The real-valued norm also tests measurability. Involutivity handles both directions.
private theorem lpNorm_conj (f : Field ℂ) : lpNorm (star f) 2 dx = lpNorm f 2 dx := by
  have hm : AEStronglyMeasurable (star f) dx ↔ AEStronglyMeasurable f dx :=
    ⟨fun h => by simpa only [star_star] using h.star, fun h => h.star⟩
  unfold lpNorm
  by_cases hf : AEStronglyMeasurable f dx
  · rw [if_pos (hm.mpr hf), if_pos hf, eLpNorm_star]
  · rw [if_neg (mt hm.mp hf), if_neg hf]

private theorem h₂_conj {f : Field ℂ} (h : H₂ f) : H₂ (star f) := by
  refine ⟨h.1.star, ?_⟩
  intro ε hε
  obtain ⟨φ, hφ, happrox⟩ := h.2 ε hε
  refine ⟨star φ, test_conj hφ, ?_⟩
  rwa [← star_sub, lpNorm_conj]

private theorem z_conj {v : Jet ℂ} (h : Z v) : Z (conjJet v) := by
  obtain ⟨⟨hd, hdd⟩, hu, h₁, h₂, htest, htr⟩ := h
  refine ⟨⟨fun i k => weak_conj (hd i k), fun i j k => weak_conj (hdd i j k)⟩,
    hu.star, fun i => (h₁ i).star, fun i j => (h₂ i j).star, ?_, ?_⟩
  rotate_left
  · intro i k
    have h := weak_conj (htr i k)
    have e : (star fun x => v.u x k - (0 : Idx → ℂ) k) =
        fun x => star (v.u x k) - (0 : Idx → ℂ) k := by
      funext x; simp
    rw [e] at h
    exact h
  intro ε hε
  obtain ⟨φ, hφ, happrox⟩ := htest ε hε
  refine ⟨star φ, test_conj hφ, ?_⟩
  intro i
  change lpNorm (star (v.d i) - partialD i (star φ)) 2 dx < ε
  rw [partialD_conj, ← star_sub, lpNorm_conj]
  exact happrox i

private theorem lin_conj (l : ℝ) (u : Jet ℝ) (v : Jet ℂ) (x : Point) (k : Idx) :
    lin l u (conjJet v) x k = star (lin l u v x k) := by
  simp only [lin, lap, Karman.Wake.conv, conjJet, Pi.star_apply, Complex.star_def,
    map_add, map_mul, map_sub, RCLike.conj_ofReal]

private theorem shifted_conj {l : ℝ} {u : Jet ℝ} {z : ℂ} {v : Jet ℂ} {f : Field ℂ}
    (h : Shifted l u z v f) : Shifted l u (star z) (conjJet v) (star f) := by
  obtain ⟨hv, hu, hf, p, ⟨hp, hg⟩, he⟩ := h
  refine ⟨z_conj hv, h₂_conj hu, h₂_conj hf, conjPressure p,
    ⟨fun i => weak_conj (hp i), hg.star⟩, ?_⟩
  filter_upwards [he] with x hx
  intro k
  rw [lin_conj]
  simpa only [conjJet, conjPressure, Pi.star_apply, star_sub, star_mul', star_add] using
    congrArg (star : ℂ → ℂ) (hx k)

/-- Conjugation carries a simple mode to a simple mode at the conjugate parameter. -/
theorem simple_conj {l : ℝ} {u : Jet ℝ} {z : ℂ} (h : Simple l u z) :
    Simple l u (star z) := by
  obtain ⟨v, hv, hne, hker, hchain⟩ := h
  refine ⟨conjJet v, ?_, ?_, ?_, ?_⟩
  · simpa only [star_zero] using shifted_conj hv
  · intro hz
    change star v.u =ᵐ[dx] 0 at hz
    exact hne (by simpa only [star_star, star_zero] using hz.star)
  · intro w hw
    obtain ⟨c, hc⟩ := hker (conjJet w) (by
      simpa only [star_star, star_zero] using shifted_conj hw)
    change star w.u =ᵐ[dx] c • v.u at hc
    refine ⟨star c, ?_⟩
    simpa only [conjJet, star_star, star_smul] using hc.star
  · rintro ⟨w, hw⟩
    apply hchain
    refine ⟨conjJet w, ?_⟩
    change Shifted l u (star z) w (star v.u) at hw
    simpa only [star_star] using shifted_conj hw

#print axioms simple_conj

end Karman.Wake
