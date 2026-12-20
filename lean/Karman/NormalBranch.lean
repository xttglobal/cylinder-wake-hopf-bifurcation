import Karman.NormalIFT
import Karman.ImplicitParity

/-! The analytic normalized wake branch and its even scalar parameters. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- Reflection of a normalized solution reverses its amplitude while preserving
length and frequency. Local uniqueness makes both scalar functions even. -/
theorem normal_branch {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ℝ → X →L[ℝ] Y) (B : X →L[ℝ] Y) (v : X) (l w : ℝ)
    (π : Y →L[ℝ] ℂ) (m : ℂ) (hm : m.re ≠ 0) (ht : AnalyticAt ℝ T l)
    (hπ : ∀ x, π (T l x) = 0)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (ι : Z →L[ℝ] X) (hinj : Function.Injective ((T l).comp ι))
    (hsur : ∀ y, π y = 0 → ∃ z, T l (ι z) = y)
    (ha : π (deriv T l v) = -m) (hb : π (B v) = Complex.I)
    (N : X →L[ℝ] X →L[ℝ] Y) (hv : T l v = 0)
    (R : Z →L[ℝ] Z)
    (he : ∀ x : ℝ, ∀ z : Z, ∀ t f : ℝ,
      let p := v + ι z
      let r := v + ι (R z)
      T t p + (f - w) • B p + (x * t) • N p p = 0 →
      T t r + (f - w) • B r + (-x * t) • N r r = 0) :
    ∃ (L W : ℝ → ℝ) (Q : ℝ → X),
      L 0 = l ∧ W 0 = w ∧ Q 0 = v ∧ AnalyticAt ℝ L 0 ∧ AnalyticAt ℝ W 0 ∧ AnalyticAt ℝ Q 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), L (-x) = L x ∧ W (-x) = W x) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ),
        T (L x) (Q x) + (W x - w) • B (Q x) + (x * L x) • N (Q x) (Q x) = 0) ∧
      (∀ᶠ y in 𝓝 ((0 : ℝ), (0 : Z), l, w),
        let p := v + ι y.2.1
        T y.2.2.1 p + (y.2.2.2 - w) • B p + (y.1 * y.2.2.1) • N p p = 0 →
        y.2.2.1 = L y.1 ∧ y.2.2.2 = W y.1 ∧ p = Q y.1) := by
  let F := fun (x : ℝ) (z : Z × ℝ × ℝ) =>
    let p := v + ι z.1
    T z.2.1 p + (z.2.2 - w) • B p + (x * z.2.1) • N p p
  obtain ⟨G, hG0, hG, hs, hu⟩ :=
    normal_ift T B v l w π m hm ht hπ Z ι hinj hsur ha hb N hv
  let S := fun z : Z × ℝ × ℝ => (R z.1, z.2)
  have hS : Continuous S := (R.continuous.comp continuous_fst).prodMk continuous_snd
  have hfix : S (G 0) = G 0 := by simp [S, hG0]
  have parity (p : ℝ × ℝ → ℝ) : ∀ᶠ x in 𝓝 (0 : ℝ), p (G (-x)).2 = p (G x).2 := by
    refine implicit_parity F G S (fun z => p z.2) hG.continuousAt hS.continuousAt
      hfix (fun _ => rfl) hs ?_ ?_
    · exact Eventually.of_forall fun y => he y.1 y.2.1 y.2.2.1 y.2.2.2
    · rw [hG0]
      exact hu
  refine ⟨fun x => (G x).2.1, fun x => (G x).2.2, fun x => v + ι (G x).1,
    ?_, ?_, ?_, analyticAt_fst.comp (analyticAt_snd.comp hG),
    analyticAt_snd.comp (analyticAt_snd.comp hG),
    analyticAt_const.add ((ι.analyticAt _).comp (analyticAt_fst.comp hG)),
    (parity Prod.fst).and (parity Prod.snd), hs, ?_⟩
  · simp [hG0]
  · simp [hG0]
  · simp [hG0]
  · refine hu.mono fun y h hy => ?_
    have e := h hy
    exact ⟨congrArg (fun z => z.2.1) e, congrArg (fun z => z.2.2) e,
      congrArg (fun z => v + ι z.1) e⟩

#print axioms normal_branch

end Karman.Wake
